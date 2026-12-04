(** Direct parser for the pinned ConAgua assembly-text dialect. Unsupported
    text fails instead of being skipped. The artifact generator only embeds
    source strings; this Rocq function determines their instruction meanings.
    The assembly-text-to-GNU-as agreement remains the same external boundary
    as ConAgua/AsmFile/Parse.lean. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64.
Import ListNotations X64Words X64.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64Parse.

Definition bind {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some a => f a | None => None end.
Notation "x <- a ;; b" := (bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Fixpoint strip (p s : string) : option string :=
  match p,s with
  | EmptyString,_ => Some s
  | String a p,String b s => if Ascii.eqb a b then strip p s else None
  | _,_ => None end.
Definition starts (p s : string) := match strip p s with Some _ => true | None => false end.
Fixpoint breakAt (c : ascii) (s : string) : string * option string :=
  match s with
  | EmptyString => (EmptyString,None)
  | String d r => if Ascii.eqb c d then (EmptyString,Some r) else
      let '(a,b) := breakAt c r in (String d a,b)
  end.
Fixpoint splitComma (s : string) : list string :=
  match s with
  | EmptyString => [EmptyString]
  | String c r =>
      if Ascii.eqb c ","%char then EmptyString :: splitComma r else
      match splitComma r with [] => [String c EmptyString] | a::rest => String c a :: rest end
  end.
Fixpoint splitArgs (s : string) : list string :=
  match s with
  | EmptyString => [EmptyString]
  | String c r =>
      match r with
      | String d t => if Ascii.eqb c ","%char && Ascii.eqb d " "%char then
          EmptyString :: splitArgs t else
          match splitArgs r with [] => [String c EmptyString] | a::rest => String c a :: rest end
      | EmptyString => [String c EmptyString]
      end
  end.
Fixpoint stripLast (c : ascii) (s : string) : option string :=
  match s with
  | EmptyString => None
  | String d EmptyString => if Ascii.eqb c d then Some EmptyString else None
  | String d r => option_map (String d) (stripLast c r)
  end.
Definition between (lo hi : nat) (c : ascii) :=
  (lo <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? hi)%nat.
Definition alpha c := between 65 90 c || between 97 122 c.
Definition initial c := alpha c || Ascii.eqb c "_"%char || Ascii.eqb c "."%char.
Definition subsequent c := initial c || between 48 57 c.
Fixpoint allChars (p : ascii -> bool) (s : string) :=
  match s with EmptyString => true | String c r => p c && allChars p r end.
Definition isName s := match s with EmptyString=>false | String c r => initial c && allChars subsequent r end.
Definition name s := if isName s then Some s else None.
Fixpoint digits (acc : Z) (s : string) : option Z :=
  match s with
  | EmptyString => Some acc
  | String c r => if between 48 57 c then digits (10*acc + Z.of_nat (nat_of_ascii c - 48)) r else None
  end.
Definition decimal (s : string) : option Z :=
  match s with
  | EmptyString => None
  | String c r =>
      if Ascii.eqb c "0"%char && negb (String.eqb r EmptyString) then None else digits 0 s
  end.
Definition integer (s : string) : option Z :=
  let v := match strip "-" s with Some t => option_map Z.opp (decimal t) | None => decimal s end in
  z <- v ;; if ((-halfModulus <=? z) && (z <? halfModulus)) then Some z else None.
Definition reg64 (s : string) : option reg :=
  match s with
  | "%rax"=>Some RAX | "%rbx"=>Some RBX | "%rcx"=>Some RCX | "%rdx"=>Some RDX
  | "%rsi"=>Some RSI | "%rdi"=>Some RDI | "%rsp"=>Some RSP | "%rbp"=>Some RBP
  | "%r8"=>Some R8 | "%r9"=>Some R9 | "%r10"=>Some R10 | "%r11"=>Some R11
  | "%r12"=>Some R12 | "%r13"=>Some R13 | "%r14"=>Some R14 | "%r15"=>Some R15
  | _=>None end.
Definition reg32 (s : string) : option reg :=
  match s with
  | "%eax"=>Some RAX | "%ebx"=>Some RBX | "%ecx"=>Some RCX | "%edx"=>Some RDX
  | "%esi"=>Some RSI | "%edi"=>Some RDI | "%esp"=>Some RSP | "%ebp"=>Some RBP
  | "%r8d"=>Some R8 | "%r9d"=>Some R9 | "%r10d"=>Some R10 | "%r11d"=>Some R11
  | "%r12d"=>Some R12 | "%r13d"=>Some R13 | "%r14d"=>Some R14 | "%r15d"=>Some R15
  | _=>None end.
(** Low-register byte names for compileS.St8, an extension beyond the
    instruction forms occurring in the pinned committed checker artifact. *)
Definition reg8low (s : string) : option reg := match s with
  | "%al"=>Some RAX | "%bl"=>Some RBX | "%cl"=>Some RCX | "%dl"=>Some RDX
  | "%sil"=>Some RSI | "%dil"=>Some RDI | "%spl"=>Some RSP | "%bpl"=>Some RBP
  | "%r8b"=>Some R8 | "%r9b"=>Some R9 | "%r10b"=>Some R10 | "%r11b"=>Some R11
  | "%r12b"=>Some R12 | "%r13b"=>Some R13 | "%r14b"=>Some R14 | "%r15b"=>Some R15
  | _=>None end.
Definition parseScale s := match s with "1"=>Some Sc1 | "2"=>Some Sc2 | "4"=>Some Sc4 | "8"=>Some Sc8 | _=>None end.
Definition mem (s : string) : option address :=
  let '(pre,rest) := breakAt "("%char s in
  rest <- rest ;; inner <- stripLast ")"%char rest ;;
  disp <- (if String.eqb pre EmptyString then Some 0 else integer pre) ;;
  match splitComma inner with
  | [b] => b <- reg64 b ;; Some (Addr b None disp)
  | [b;x;sc] => b <- reg64 b ;; x <- reg64 x ;; sc <- parseScale sc ;; Some (Addr b (Some (x,sc)) disp)
  | _ => None end.
Definition parseRM s := if starts "%" s then option_map Reg (reg64 s) else option_map Mem (mem s).
Definition opnd s := match strip "$" s with
  | Some t => option_map Imm (integer t) | None => option_map RM (parseRM s) end.
Definition parseCount s := if String.eqb s "%cl" then Some CLow else
  t <- strip "$" s ;; option_map CImm (integer t).
Definition cc s := match s with
  | "o"=>Some CO | "no"=>Some CNO | "b"=>Some CB | "ae"=>Some CAE
  | "e"=>Some CE | "ne"=>Some CNE | "be"=>Some CBE | "a"=>Some CA
  | "s"=>Some CS | "ns"=>Some CNS | "p"=>Some CP | "np"=>Some CNP
  | "l"=>Some CL | "ge"=>Some CGE | "le"=>Some CLE | "g"=>Some CG
  | _=>None end.
Definition two args := match args with
  | [a;b] => if negb (starts "%" a) && negb (starts "$" a) && negb (starts "%" b)
             then None else Some (a,b)
  | _=>None end.
Definition one {A} (args : list A) := match args with [a]=>Some a | _=>None end.
Definition binop op args := p <- two args ;; let '(a,b) := p in
  src <- opnd a ;; dst <- parseRM b ;; Some (Bin op dst src).
Definition shiftop op args := p <- two args ;; let '(a,b) := p in
  c <- parseCount a ;; dst <- parseRM b ;; Some (Shift op dst c).
Definition instr (line : string) : option instruction :=
  let '(mn,rest) := breakAt " "%char line in
  let args := match rest with None=>[] | Some t=>splitArgs t end in
  match mn with
  | "movq" => p <- two args ;; let '(a,b) := p in src <- opnd a ;; dst <- parseRM b ;; Some (Mov64 dst src)
  | "addq" => binop Add args | "subq" => binop Sub args
  | "andq" => binop And args | "orq" => binop Or args | "xorq" => binop Xor args
  | "cmpq" => p <- two args ;; let '(a,b) := p in src <- opnd a ;; dst <- parseRM b ;; Some (Cmp dst src)
  | "imulq" => p <- two args ;; let '(a,b) := p in src <- opnd a ;; dst <- reg64 b ;; Some (IMul dst src)
  | "mulq" => a <- one args ;; option_map Mul (parseRM a)
  | "shlq" => shiftop Shl args | "shrq" => shiftop Shr args | "sarq" => shiftop Sar args
  | "lea" => p <- two args ;; let '(a,b) := p in src <- mem a ;; dst <- reg64 b ;; Some (Lea dst src)
  | "movl" => match args with
      | [a;b] => if starts "%" a then
          src <- reg32 a ;; dst <- mem b ;; Some (Mov32 (Mem dst) (Reg src)) else
          src <- mem a ;; dst <- reg32 b ;; Some (Mov32 (Reg dst) (Mem src))
      | _=>None end
  | "movb" => p <- two args ;; let '(a,b) := p in src <- reg8low a ;; dst <- mem b ;; Some (Mov8 dst src)
  | "movzbq" => p <- two args ;; let '(a,b) := p in src <- mem a ;; dst <- reg64 b ;; Some (MovZX8 dst src)
  | "pushq" => a <- one args ;; option_map Push (opnd a)
  | "popq" => a <- one args ;; option_map Pop (parseRM a)
  | "jmp" => a <- one args ;; option_map Jump (name a)
  | "call" => a <- one args ;; option_map Call (name a)
  | "ret" => match args with []=>Some Ret | _=>None end
  | _ => match strip "cmov" mn with
      | Some t => c <- cc t ;; p <- two args ;; let '(a,b) := p in
          src <- parseRM a ;; dst <- reg64 b ;; Some (Cmov c dst src)
      | None => t <- strip "j" mn ;; c <- cc t ;; a <- one args ;; l <- name a ;; Some (JumpIf c l)
      end
  end.

Inductive section := Text | Rodata | Note.
Inductive directive := Label : string -> directive | Instruction : instruction -> directive.
Record dataline := DataLine { dataName : string; isQuad : bool; values : list Z }.
Fixpoint mapOption {A B} (f : A -> option B) (xs : list A) : option (list B) :=
  match xs with []=>Some [] | x::xs=>y <- f x ;; ys <- mapOption f xs ;; Some (y::ys) end.
Definition byteInt s := v <- integer s ;; if (0 <=? v) && (v <? 256) then Some v else None.
Definition dataLine line :=
  let '(lab,rest) := breakAt ":"%char line in
  rest <- rest ;; lab <- name lab ;;
  if String.eqb rest EmptyString then Some (DataLine lab false []) else
  match strip " .quad " rest with
  | Some s => z <- integer s ;; Some (DataLine lab true [z])
  | None => s <- strip " .byte " rest ;; vs <- mapOption byteInt (splitArgs s) ;;
      Some (DataLine lab false vs)
  end.
Definition parseLine (sec : section) (line : string) : option (section * option directive * option dataline) :=
  if String.eqb line EmptyString then Some (sec,None,None) else
  if String.eqb line ".text" then
    match sec with Text=>Some (Text,None,None) | _=>None end else
  if String.eqb line ".section .rodata" then Some (Rodata,None,None) else
  if String.eqb line ".section .note.GNU-stack,"""",@progbits" then Some (Note,None,None) else
  match strip ".globl " line with
  | Some s => lab <- name s ;; Some (sec,None,None)
  | None => match sec with
      | Text => match stripLast ":"%char line with
          | Some l => lab <- name l ;; Some (sec,Some (Label lab),None)
          | None => i <- instr line ;; Some (sec,Some (Instruction i),None)
          end
      | Rodata => d <- dataLine line ;; Some (sec,None,Some d)
      | Note => None
      end
  end.
Record asmfile := AsmFile { code : list directive; rodata : list dataline }.
Definition emptyFile := AsmFile [] [].
Definition appendFile a b := AsmFile (code a ++ code b) (rodata a ++ rodata b).
Definition singleFile (d : option directive) (v : option dataline) :=
  AsmFile (match d with None=>[] | Some x=>[x] end) (match v with None=>[] | Some x=>[x] end).
Fixpoint parseLines (sec : section) (lines : list string) : option (section * asmfile) :=
  match lines with
  | [] => Some (sec,emptyFile)
  | l::ls => p <- parseLine sec l ;; let '(sec,d,v) := p in
      rest <- parseLines sec ls ;; let '(sec,f) := rest in Some (sec,appendFile (singleFile d v) f)
  end.
Definition sectionEq x y := match x,y with Text,Text | Rodata,Rodata | Note,Note=>true | _,_=>false end.
Definition chunkValid s t lines :=
  match parseLines s lines with Some (u,_) => sectionEq u t | None=>false end.
Definition decoded s lines :=
  match parseLines s lines with Some (_,f)=>f | None=>emptyFile end.
Lemma sectionEq_spec s t : sectionEq s t = true <-> s=t.
Proof. destruct s,t; cbn; split; congruence. Qed.
Lemma chunkValid_spec s t ls : chunkValid s t ls = true ->
  parseLines s ls = Some (t,decoded s ls).
Proof.
  unfold chunkValid,decoded. destruct (parseLines s ls) as [[u f]|]; [|discriminate].
  intro H; apply sectionEq_spec in H; subst; reflexivity.
Qed.
Lemma appendFile_assoc a b c : appendFile (appendFile a b) c = appendFile a (appendFile b c).
Proof. destruct a,b,c; unfold appendFile; cbn; now rewrite !app_assoc. Qed.
Lemma appendFile_empty_l a : appendFile emptyFile a = a.
Proof. destruct a; reflexivity. Qed.
Lemma parseLines_app s ls rs : parseLines s (ls ++ rs) =
  (p <- parseLines s ls ;; let '(t,a) := p in q <- parseLines t rs ;;
   let '(u,b) := q in Some (u,appendFile a b)).
Proof.
  revert s. induction ls as [|l ls IH]; intro s; cbn [parseLines app bind].
  - destruct (parseLines s rs) as [[u b]|]; cbn; [now rewrite appendFile_empty_l|reflexivity].
  - destruct (parseLine s l) as [[[t d] v]|]; cbn [bind]; [|reflexivity].
    rewrite IH. destruct (parseLines t ls) as [[u a]|]; cbn [bind]; [|reflexivity].
    destruct (parseLines u rs) as [[w b]|]; cbn [bind]; [|reflexivity].
    now rewrite appendFile_assoc.
Qed.

(** Chunking only bounds the size of a kernel computation. These certificates
    contain actual parse equalities, not assumptions about program behavior. *)
Record certifiedChunk := CertifiedChunk {
  chunkStart : section;
  chunkEnd : section;
  chunkSource : list string;
  chunkFile : asmfile;
  chunkProof : parseLines chunkStart chunkSource = Some (chunkEnd,chunkFile)
}.
Fixpoint joinsSource (cs : list certifiedChunk) : list string :=
  match cs with []=>[] | c::cs=>(chunkSource c ++ joinsSource cs)%list end.
Fixpoint joinsFile (cs : list certifiedChunk) :=
  match cs with []=>emptyFile | c::cs=>appendFile (chunkFile c) (joinsFile cs) end.
Fixpoint joinsValid s t (cs : list certifiedChunk) :=
  match cs with
  | []=>sectionEq s t
  | c::cs=>sectionEq s (chunkStart c) && joinsValid (chunkEnd c) t cs
  end.
Theorem certifiedChunks_parse s t cs : joinsValid s t cs = true ->
  parseLines s (joinsSource cs) = Some (t,joinsFile cs).
Proof.
  revert s t. induction cs as [|c cs IH]; intros s t H; cbn in *.
  - apply sectionEq_spec in H; subst; reflexivity.
  - apply Bool.andb_true_iff in H as [H K]. apply sectionEq_spec in H; subst.
    rewrite parseLines_app,chunkProof. cbn [bind]. now rewrite (IH _ _ K).
Qed.

Example parse_real_entry : instr "movq $6253472382976, %rax" = Some (Mov64 (Reg RAX) (Imm 6253472382976)).
Proof. vm_compute; reflexivity. Qed.
Example reject_two_memory : instr "movq (%rax), (%rbx)" = None.
Proof. vm_compute; reflexivity. Qed.
Example reject_leading_zero : integer "010" = None.
Proof. vm_compute; reflexivity. Qed.
Example reject_unsigned_immediate : integer "9223372036854775808" = None.
Proof. vm_compute; reflexivity. Qed.
Example parse_indexed_byte : instr "movzbq 5807(%r15,%rax,1), %rax" =
  Some (MovZX8 RAX (Addr R15 (Some (RAX,Sc1)) 5807)).
Proof. vm_compute; reflexivity. Qed.
Example reject_ignored_directive : parseLine Text ".align 16" = None.
Proof. vm_compute; reflexivity. Qed.
Example parse_emitted_byte_store : instr "movb %dl, (%rcx,%rax,1)" = Some (Mov8 (Addr RCX (Some (RAX,Sc1)) 0) RDX).
Proof. vm_compute; reflexivity. Qed.
Example reject_high_byte_store : instr "movb %ah, (%rcx)" = None.
Proof. vm_compute; reflexivity. Qed.
End X64Parse.
