(** Scalar x64 semantics for the complete instruction subset accepted by
    ConAgua/AsmFile/Parse.lean at the revision in UPSTREAM.lock.json.

    Reference: Kraken ba12834902fd19e837c97d0e5ea585d41348ee7e,
    X64/{Syntax,Semantics,OmniSemantics}.lean. The representation is genuinely
    fixed-width, memory is byte-addressed and little-endian, and undefined
    flags are universal nondeterminism. No checker operation is a machine
    primitive. Labels/next instruction addresses are supplied by a layout,
    just as in Kraken's Host. This module does not establish that the staged
    checker is correctly compiled or that GNU as implements this semantics. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words.
Import ListNotations X64Words.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64.

Inductive reg := RAX | RBX | RCX | RDX | RSI | RDI | RSP | RBP
               | R8 | R9 | R10 | R11 | R12 | R13 | R14 | R15.
Definition reg_eq_dec : forall x y : reg, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition registers := reg -> word.
Definition putReg (rs : registers) (r : reg) (v : word) : registers :=
  fun q => if reg_eq_dec q r then v else rs q.
Lemma putReg_same rs r v : putReg rs r v r = v.
Proof. unfold putReg. destruct (reg_eq_dec r r); congruence. Qed.
Lemma putReg_other rs r q v : q <> r -> putReg rs r v q = rs q.
Proof. intro H; unfold putReg. destruct (reg_eq_dec q r); congruence. Qed.

Record flags := Flags { cf : bool; pf : bool; af : bool;
                        zf : bool; sf : bool; ofl : bool }.
Inductive condition := CO | CNO | CB | CAE | CE | CNE | CBE | CA
                     | CS | CNS | CP | CNP | CL | CGE | CLE | CG.
Definition test (c : condition) (f : flags) : bool :=
  match c with
  | CO => ofl f | CNO => negb (ofl f)
  | CB => cf f | CAE => negb (cf f)
  | CE => zf f | CNE => negb (zf f)
  | CBE => cf f || zf f | CA => negb (cf f) && negb (zf f)
  | CS => sf f | CNS => negb (sf f)
  | CP => pf f | CNP => negb (pf f)
  | CL => xorb (sf f) (ofl f) | CGE => Bool.eqb (sf f) (ofl f)
  | CLE => xorb (sf f) (ofl f) || zf f
  | CG => negb (zf f) && Bool.eqb (sf f) (ofl f)
  end.
Fixpoint parity (n : nat) (z : Z) : bool :=
  match n with O => true | Datatypes.S n =>
    xorb (Z.odd z) (parity n (z/2)) end.
Definition fromResult (v : word) (c a o : bool) : flags :=
  Flags c (parity 8 (U v)) a (Z.eqb (U v) 0) (msb v) o.
Definition addFlags (a b v : word) :=
  fromResult v (negb (Z.eqb (U v) (U a + U b)))
    (negb (Z.eqb (U v mod 16) (U a mod 16 + U b mod 16)))
    (negb (Z.eqb (S v) (S a + S b))).
Definition subFlags (a b v : word) :=
  fromResult v (negb (Z.eqb (U v) (U a - U b)))
    (negb (Z.eqb (U v mod 16) (U a mod 16 - U b mod 16)))
    (negb (Z.eqb (S v) (S a - S b))).

Definition memory := word -> option byte.
Definition putByte (m : memory) (a : word) (b : byte) : memory :=
  fun q => if eqb q a then Some b else m q.
Fixpoint load (n : nat) (m : memory) (a : word) : option Z :=
  match n with
  | O => Some 0
  | Datatypes.S n =>
    match m a, load n m (add a (W 1)) with
    | Some b, Some v => Some (UB b + 256*v)
    | _,_ => None
    end
  end.
Fixpoint store (n : nat) (m : memory) (a : word) (v : Z) : memory :=
  match n with
  | O => m
  | Datatypes.S n => store n (putByte m a (B v)) (add a (W 1)) (v/256)
  end.

Record data := Data { regs : registers; status : flags; dmem : memory;
                      zmms : nat -> bits 512 }.
Record state := State { machine : data; pc : word }.
Definition setReg (s : data) r v := Data (putReg (regs s) r v) (status s) (dmem s) (zmms s).
Definition setFlags (s : data) f := Data (regs s) f (dmem s) (zmms s).
Definition setMem (s : data) m := Data (regs s) (status s) m (zmms s).

(** These effects preserve the reference distinction between owned memory
    and external/MMIO memory. As in Kraken's Effects.All, the total-correctness
    judgment below rejects external accesses, and erases access requests. *)
Inductive effect (A : Type) : Type :=
| Done : A -> effect A
| Invalid : effect A
| ReadAccess : word -> nat -> effect A -> effect A
| WriteAccess : word -> nat -> effect A -> effect A
| ExecAccess : word -> word -> effect A -> effect A
| ExternalLoad : memory -> word -> nat -> (Z -> memory -> effect A) -> effect A
| ExternalStore : memory -> word -> nat -> Z -> (memory -> effect A) -> effect A
| Undefined : (bool -> effect A) -> effect A.
Arguments Done {A} _.
Arguments Invalid {A}.
Arguments ReadAccess {A} _ _ _.
Arguments WriteAccess {A} _ _ _.
Arguments ExecAccess {A} _ _ _.
Arguments ExternalLoad {A} _ _ _ _.
Arguments ExternalStore {A} _ _ _ _ _.
Arguments Undefined {A} _.
Fixpoint All {A} (Q : A -> Prop) (e : effect A) : Prop :=
  match e with
  | Done a => Q a
  | Invalid | ExternalLoad _ _ _ _ | ExternalStore _ _ _ _ _ => False
  | ReadAccess _ _ e | WriteAccess _ _ e | ExecAccess _ _ e => All Q e
  | Undefined k => forall b, All Q (k b)
  end.
Lemma All_mono A (P Q : A -> Prop) e :
  (forall x, P x -> Q x) -> All P e -> All Q e.
Proof.
  intros H. induction e; cbn; intuition.
Qed.
Definition readMem {A} (n : nat) (s : data) (a : word)
    (k : word -> data -> effect A) : effect A :=
  ReadAccess a n
    (match load n (dmem s) a with
     | Some v => k (W v) s
     | None => ExternalLoad (dmem s) a n (fun v m => k (W v) (setMem s m))
     end).
Definition writeMem {A} (n : nat) (s : data) (a v : word)
    (k : data -> effect A) : effect A :=
  WriteAccess a n
    (match load n (dmem s) a with
     | Some _ => k (setMem s (store n (dmem s) a (U v)))
     | None => ExternalStore (dmem s) a n (U v) (fun m => k (setMem s m))
     end).

Inductive scale := Sc1 | Sc2 | Sc4 | Sc8.
Definition scaleZ s : Z := match s with Sc1=>1 | Sc2=>2 | Sc4=>4 | Sc8=>8 end.
Record address := Addr { base : reg; index : option (reg * scale); displacement : Z }.
Definition addr (s : data) (a : address) : word :=
  W (U (regs s (base a)) + displacement a +
     match index a with None => 0 | Some (r,sc) => scaleZ sc * U (regs s r) end).
Inductive rm := Reg : reg -> rm | Mem : address -> rm.
Inductive operand := RM : rm -> operand | Imm : Z -> operand.
Inductive count := CLow | CImm : Z -> count.
Definition shiftCount (s : data) c :=
  match c with CLow => U (regs s RCX) mod 64 | CImm z => z mod 64 end.
Definition readRM {A} (n : nat) (s : data) (r : rm)
    (k : word -> data -> effect A) : effect A :=
  match r with Reg r => k (W (U (regs s r) mod (2 ^ (8 * Z.of_nat n)))) s
             | Mem a => readMem n s (addr s a) k end.
Definition readOp {A} (s : data) (v : operand)
    (k : word -> data -> effect A) : effect A :=
  match v with RM r => readRM 8 s r k | Imm z => k (W z) s end.
Definition writeRM {A} (n : nat) (s : data) (r : rm) (v : word)
    (k : data -> effect A) : effect A :=
  match r with
  | Reg r => k (setReg s r (W (U v mod (2 ^ (8 * Z.of_nat n)))))
  | Mem a => writeMem n s (addr s a) v k
  end.
Inductive binary := Add | Sub | And | Or | Xor.
Inductive shift := Shl | Shr | Sar.
Inductive instruction :=
| Mov64 : rm -> operand -> instruction
| Mov32 : rm -> rm -> instruction
| MovZX8 : reg -> address -> instruction
| Lea : reg -> address -> instruction
| Bin : binary -> rm -> operand -> instruction
| Cmp : rm -> operand -> instruction
| IMul : reg -> operand -> instruction
| Mul : rm -> instruction
| Shift : shift -> rm -> count -> instruction
| Cmov : condition -> reg -> rm -> instruction
| Push : operand -> instruction
| Pop : rm -> instruction
| Jump : string -> instruction
| JumpIf : condition -> string -> instruction
| Call : string -> instruction
| Ret : instruction
(** Low-byte register store emitted by general compileS.St8. The committed
    checker artifact does not use this additional instruction. *)
| Mov8 : address -> reg -> instruction.

Definition undefinedProduct {A} (s : data) (overflow : bool)
    (k : data -> effect A) :=
  Undefined (fun sf => Undefined (fun zf => Undefined (fun af => Undefined (fun pf =>
    k (setFlags s (Flags overflow pf af zf sf overflow)))))).

Definition interp {A} (labels : string -> word) (nextPC : word)
    (i : instruction) (s : data) (next : data -> effect A)
    (jump : word -> data -> effect A) : effect A :=
  match i with
  | Mov64 dst src => readOp s src (fun v s => writeRM 8 s dst v next)
  | Mov32 dst src => readRM 4 s src (fun v s => writeRM 4 s dst v next)
  | Mov8 dst src => readRM 1 s (Reg src) (fun v s => writeMem 1 s (addr s dst) v next)
  | MovZX8 dst src => readMem 1 s (addr s src) (fun v s => next (setReg s dst v))
  | Lea dst src => next (setReg s dst (addr s src))
  | Bin op dst src =>
    match op with
    | Add | Sub => readOp s src (fun a s => readRM 8 s dst (fun b s =>
      let v := match op with Add => add a b | _ => sub b a end in
      let f := match op with Add => addFlags a b v | _ => subFlags b a v end in
      writeRM 8 (setFlags s f) dst v next))
    | And | Or | Xor => readRM 8 s dst (fun a s => readOp s src (fun b s =>
      let v := W (match op with And => Z.land (U a) (U b)
                  | Or => Z.lor (U a) (U b) | _ => Z.lxor (U a) (U b) end) in
      Undefined (fun af => writeRM 8 (setFlags s (fromResult v false af false)) dst v next)))
    end
  | Cmp a b => readRM 8 s a (fun a s => readOp s b (fun b s =>
      next (setFlags s (subFlags a b (sub a b)))))
  | IMul dst src => readRM 8 s (Reg dst) (fun a s => readOp s src (fun b s =>
      let v := mul a b in undefinedProduct (setReg s dst v)
        (negb (Z.eqb (S v) (S a * S b))) next))
  | Mul src => let a := regs s RAX in readRM 8 s src (fun b s =>
      let v := U a * U b in
      undefinedProduct (setReg (setReg s RAX (W v)) RDX (W (Z.shiftr v 64)))
        (negb (Z.eqb (U (W v)) v)) next)
  | Shift sh dst count => readRM 8 s dst (fun a s =>
      let c := shiftCount s count in
      if Z.eqb c 0 then writeRM 8 s dst a next else
      let v := W (match sh with Shl => Z.shiftl (U a) c
                    | Shr => Z.shiftr (U a) c | Sar => Z.shiftr (S a) c end) in
      let cf := match sh with
                | Shl => msb (W (Z.shiftl (U a) (c-1)))
                | Shr => Z.testbit (U a) (c-1)
                | Sar => Z.testbit (Z.shiftr (S a) (c-1)) 0 end in
      Undefined (fun af =>
        let finish ofl := writeRM 8 (setFlags s (fromResult v cf af ofl)) dst v next in
        if Z.eqb c 1 then finish
          (match sh with Shl => xorb (msb v) (msb a) | Shr => msb a | Sar => false end)
        else Undefined finish))
  | Cmov cc dst src => readRM 8 s src (fun v s =>
      next (setReg s dst (if test cc (status s) then v else regs s dst)))
  | Push src => readOp s src (fun v s =>
      let sp := sub (regs s RSP) (W 8) in
      writeMem 8 s sp v (fun s => next (setReg s RSP sp)))
  | Pop dst => let sp := regs s RSP in readMem 8 s sp (fun v s =>
      writeRM 8 (setReg s RSP (add sp (W 8))) dst v next)
  | Jump target => jump (labels target) s
  | JumpIf cc target => if test cc (status s) then jump (labels target) s else next s
  | Call target => let sp := sub (regs s RSP) (W 8) in
      writeMem 8 (setReg s RSP sp) sp nextPC (jump (labels target))
  | Ret => let sp := regs s RSP in readMem 8 s sp (fun v s =>
      jump v (setReg s RSP (add sp (W 8))))
  end.

(** A fetch returns both the decoded instruction and the byte address after it.
    It does not identify an instruction index with a machine address. The
    artifact/layout component supplies this map and establishes its equations. *)
Record executable := Executable {
  labels : string -> word;
  fetch : word -> option (instruction * word)
}.
Definition execute (e : executable) (s : state) : effect state :=
  match fetch e (pc s) with
  | None => Invalid
  | Some (i,n) => ExecAccess (pc s) n
      (interp (labels e) n i (machine s)
        (fun d => Done (State d n)) (fun a d => Done (State d a)))
  end.
Definition step (e : executable) (s : state) (Q : state -> Prop) := All Q (execute e s).
Inductive Eventually (e : executable) (Q : state -> Prop) : state -> Prop :=
| Ev_done : forall s, Q s -> Eventually e Q s
| Ev_step : forall s P, step e s P ->
    (forall t, P t -> Eventually e Q t) -> Eventually e Q s.
Lemma eventually_step e Q s : step e s (Eventually e Q) -> Eventually e Q s.
Proof. intro H. eapply Ev_step; [exact H|auto]. Qed.
Lemma eventually_trans e P Q s : Eventually e P s ->
  (forall t, P t -> Eventually e Q t) -> Eventually e Q s.
Proof.
  intros H K; induction H; [apply K; assumption|].
  eapply Ev_step; [eassumption|eauto].
Qed.
Lemma eventually_weaken e P Q s : (forall t, P t -> Q t) ->
  Eventually e P s -> Eventually e Q s.
Proof. intros H E; eapply eventually_trans; [exact E|]. intros; apply Ev_done; auto. Qed.

Lemma readReg64 A s r (k : word -> data -> effect A) : readRM 8 s (Reg r) k = k (regs s r) s.
Proof.
  cbn [readRM]. change (k (W (U (regs s r) mod wordModulus)) s = k (regs s r) s).
  rewrite Z.mod_small by apply U_range. now rewrite W_U.
Qed.
Lemma writeReg64 A s r v (k : data -> effect A) : writeRM 8 s (Reg r) v k = k (setReg s r v).
Proof.
  cbn [writeRM]. change (k (setReg s r (W (U v mod wordModulus))) = k (setReg s r v)).
  rewrite Z.mod_small by apply U_range. now rewrite W_U.
Qed.
Lemma readMem_owned A n s a v (k : word -> data -> effect A) :
  load n (dmem s) a = Some v -> All (fun x => True) (readMem n s a k) <->
    All (fun x => True) (k (W v) s).
Proof. intro H; unfold readMem; rewrite H; reflexivity. Qed.
Lemma readMem_wp A n s a (k : word -> data -> effect A) Q :
  All Q (readMem n s a k) <->
  exists v, load n (dmem s) a = Some v /\ All Q (k (W v) s).
Proof.
  unfold readMem. destruct (load n (dmem s) a) eqn:H; cbn.
  - split; [intro K; exists z; auto|intros [v [E K]]; inversion E; auto].
  - split; [contradiction|intros [v [E K]]; discriminate].
Qed.
Lemma writeMem_wp A n s a v (k : data -> effect A) Q :
  All Q (writeMem n s a v k) <->
  (exists old, load n (dmem s) a = Some old) /\
    All Q (k (setMem s (store n (dmem s) a (U v)))).
Proof.
  unfold writeMem. destruct (load n (dmem s) a) eqn:H; cbn.
  - split; [intro K; split; [eauto|exact K]|tauto].
  - split; [contradiction|intros [[old E] K]; discriminate].
Qed.
Lemma ev_instruction e Q s i n : fetch e (pc s) = Some (i,n) ->
  All (Eventually e Q)
    (interp (labels e) n i (machine s)
      (fun d => Done (State d n)) (fun a d => Done (State d a))) ->
  Eventually e Q s.
Proof. intros H K; apply eventually_step; unfold step,execute; rewrite H; exact K. Qed.
Lemma ev_movRI e Q s n dst v : fetch e (pc s) = Some (Mov64 (Reg dst) (Imm v),n) ->
  Eventually e Q (State (setReg (machine s) dst (W v)) n) -> Eventually e Q s.
Proof.
  intros H K. eapply ev_instruction; [exact H|].
  cbn [interp readOp]. rewrite writeReg64. exact K.
Qed.
Lemma ev_movRR e Q s n dst src : fetch e (pc s) = Some (Mov64 (Reg dst) (RM (Reg src)),n) ->
  Eventually e Q (State (setReg (machine s) dst (regs (machine s) src)) n) -> Eventually e Q s.
Proof.
  intros H K. eapply ev_instruction; [exact H|].
  cbn [interp readOp]. rewrite readReg64,writeReg64. exact K.
Qed.
Lemma ev_jump e Q s n l : fetch e (pc s) = Some (Jump l,n) ->
  Eventually e Q (State (machine s) (labels e l)) -> Eventually e Q s.
Proof. intros H K; eapply ev_instruction; [exact H|exact K]. Qed.
Lemma ev_branch e Q s n c l : fetch e (pc s) = Some (JumpIf c l,n) ->
  Eventually e Q (State (machine s) (if test c (status (machine s)) then labels e l else n)) ->
  Eventually e Q s.
Proof.
  intros H K; eapply ev_instruction; [exact H|].
  cbn [interp]. destruct (test c (status (machine s))); exact K.
Qed.
End X64.
