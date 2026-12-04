(** The full staged L syntax and interpreter from pinned ConAgua/L/{Syntax,
    Semantics}.lean. All values are the same finite words used by the proved
    binary lowering. Lists implement finite arrays; lookup checks a binary
    integer index without first allocating a unary natural of that size.
    This module is an interpreter port, not the full compiler simulation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin.
Import ListNotations X64Words X64CompilerBin.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaL.

Record tiered := Tiered { arr : nat; hi : bool }.
Definition tier0 a := Tiered a false.
Definition tierA a t := Tiered a (negb (Z.eqb (Z.land (U t) 1) 0)).
Definition tierEq a b := Nat.eqb (arr a) (arr b) && Bool.eqb (hi a) (hi b).
Inductive cmp := Eq | Ne | Ult | Ule | Slt | Sle.
Definition evalCmp c a b := match c with
  | Eq=>eqb a b | Ne=>negb (eqb a b) | Ult=>U a <? U b | Ule=>U a <=? U b
  | Slt=>S a <? S b | Sle=>S a <=? S b end.
Inductive bsrc := ArrBytes : nat -> bsrc | RomBytes : list byte -> bsrc.
Inductive expr :=
| Const : word -> expr | Var : nat -> expr
| Binary : binop -> expr -> expr -> expr
| Ld8 : nat -> expr -> expr | Ld64 : nat -> expr -> expr
| Len8 : nat -> expr | Len64 : nat -> expr
| CmpW : cmp -> expr -> expr -> expr | Ldc : list byte -> expr -> expr
| Glob : nat -> expr | Ld64T : nat -> expr -> expr -> expr | Len64T : nat -> expr -> expr
| Ld8x8 : bsrc -> expr -> expr | Ld32T : nat -> expr -> expr -> expr
| Ld32H : nat -> expr -> expr -> bool -> expr.
Inductive warr := Plain : nat -> warr | Tier : nat -> expr -> warr.
Inductive cond := Compare : cmp -> expr -> expr -> cond
  | CAnd : cond -> cond -> cond | COr : cond -> cond -> cond | CNot : cond -> cond.
Inductive stmt :=
| Skip | Assign : nat -> expr -> stmt | St8 : nat -> expr -> expr -> stmt
| St64 : nat -> expr -> expr -> stmt | Seq : stmt -> stmt -> stmt
| Ite : cond -> stmt -> stmt -> stmt | While : cond -> stmt -> stmt
| Break | Return : list expr -> stmt | Call : list nat -> string -> list expr -> stmt
| Stop : expr -> stmt | GSet : nat -> expr -> stmt
| St64T : nat -> expr -> expr -> expr -> stmt
| Copy64 : warr -> expr -> warr -> expr -> expr -> stmt
| Copy8W : warr -> expr -> bsrc -> expr -> expr -> stmt
| Scan8 : nat -> bsrc -> expr -> expr -> list byte -> stmt
| St32T : nat -> expr -> expr -> expr -> stmt.
Record fundecl := FunDecl { nparams : nat; nlocals : nat; body : stmt }.
Definition program := list (string * fundecl).
Record mem := Mem { bytes : nat -> list byte; words : tiered -> list word; globals : nat -> word }.
Record state := State { heap : mem; locals : nat -> word }.
Inductive error := OutOfFuel | OutOfBounds | NoFunction : string -> error | Aborted : word -> error.
Inductive result (A : Type) := Ok : A -> result A | Error : error -> result A.
Arguments Ok {A} _.
Arguments Error {A} _.
Definition bind {A B} (r : result A) (f : A -> result B) :=
  match r with Ok x=>f x | Error e=>Error e end.
Notation "x <- a ;; b" := (bind a (fun x => b))
  (at level 100, a at next level, right associativity).
Definition mapResult {A B} (f : A -> B) r := bind r (fun x=>Ok (f x)).
Definition checked {A} (x : option A) := match x with Some a=>Ok a | None=>Error OutOfBounds end.
Fixpoint getZ {A} (xs : list A) (i : Z) : option A :=
  match xs with []=>None | x::xs=>if Z.eqb i 0 then Some x else
    if 0 <? i then getZ xs (i-1) else None end.
Fixpoint setZ {A} (xs : list A) (i : Z) (v : A) : list A :=
  match xs with []=>[] | x::xs=>if Z.eqb i 0 then v::xs else
    if 0 <? i then x::setZ xs (i-1) v else x::xs end.
Definition getD {A} (d : A) xs i := match getZ xs i with Some a=>a | None=>d end.
Definition src8 m s := match s with ArrBytes a=>bytes m a | RomBytes d=>d end.
Definition len8 m a := W (Z.of_nat (List.length (bytes m a))).
Definition len64 m a := W (Z.of_nat (List.length (words m a))).
Definition set8 m a i v :=
  Mem (fun b=>if Nat.eqb b a then setZ (bytes m a) (U i) (B (U v)) else bytes m b)
    (words m) (globals m).
Definition set64 m a i v :=
  Mem (bytes m) (fun b=>if tierEq b a then setZ (words m a) (U i) v else words m b) (globals m).
Definition setGlobal m g v :=
  Mem (bytes m) (words m) (fun h=>if Nat.eqb h g then v else globals m h).
Definition half32 w i := if Z.eqb (U i mod 2) 0 then W (U w mod 4294967296) else W (U w / 4294967296).
Definition setHalf32 w i v :=
  if Z.eqb (U i mod 2) 0 then W (U w / 4294967296 * 4294967296 + U v mod 4294967296)
  else W (U v mod 4294967296 * 4294967296 + U w mod 4294967296).
Definition set32 m a i v :=
  let j:=W (U i/2) in set64 m a j (setHalf32 (getD (W 0) (words m a) (U j)) i v).
Definition half32b (high : bool) w := if high then W (Z.shiftr (U w) 32) else W (Z.land (U w) 4294967295).
Fixpoint leBytes (xs : list byte) : Z := match xs with []=>0 | b::xs=>UB b+256*leBytes xs end.
Fixpoint skipZ {A} (xs : list A) (i : Z) : list A := match xs with
  | []=>[] | _::rest=>if 0 <? i then skipZ rest (i-1) else xs end.
Definition le64 xs i := W (leBytes (firstn 8 (skipZ xs i))).

Definition ld8 m a i := mapResult (fun b=>W (UB b)) (checked (getZ (bytes m a) (U i))).
Definition ld64 m a i := checked (getZ (words m a) (U i)).
Definition ldc d i := mapResult (fun b=>W (UB b)) (checked (getZ d (U i))).
Definition ld8x8 m s i := let b:=src8 m s in
  if U i+8 <=? Z.of_nat (List.length b) then Ok (le64 b (U i)) else Error OutOfBounds.
Definition ld32 m a i := w <- checked (getZ (words m a) (U i/2)) ;; Ok (half32 w i).
Fixpoint evalE (e : expr) (s : state) : result word :=
  match e with
  | Const w=>Ok w | Var x=>Ok (locals s x)
  | Binary op a b=>x <- evalE a s ;; y <- evalE b s ;; Ok (evalBin op x y)
  | Ld8 a i=>j <- evalE i s ;; ld8 (heap s) a j
  | Ld64 a i=>j <- evalE i s ;; ld64 (heap s) (tier0 a) j
  | Len8 a=>Ok (len8 (heap s) a) | Len64 a=>Ok (len64 (heap s) (tier0 a))
  | CmpW c a b=>x <- evalE a s ;; y <- evalE b s ;; Ok (if evalCmp c x y then W 1 else W 0)
  | Ldc d i=>j <- evalE i s ;; ldc d j | Glob g=>Ok (globals (heap s) g)
  | Ld64T a t i=>u <- evalE t s ;; j <- evalE i s ;; ld64 (heap s) (tierA a u) j
  | Len64T a t=>u <- evalE t s ;; Ok (len64 (heap s) (tierA a u))
  | Ld8x8 b i=>j <- evalE i s ;; ld8x8 (heap s) b j
  | Ld32T a t i=>u <- evalE t s ;; j <- evalE i s ;; ld32 (heap s) (tierA a u) j
  | Ld32H a t i high=>u <- evalE t s ;; j <- evalE i s ;; w <- ld64 (heap s) (tierA a u) j ;; Ok (half32b high w)
  end.
Definition evalWarr a s := match a with Plain a=>Ok (tier0 a) | Tier a t=>u <- evalE t s ;; Ok (tierA a u) end.
Fixpoint evalC c s : result bool := match c with
  | Compare c a b=>x <- evalE a s ;; y <- evalE b s ;; Ok (evalCmp c x y)
  | CAnd p q=>b <- evalC p s ;; if b then evalC q s else Ok false
  | COr p q=>b <- evalC p s ;; if b then Ok true else evalC q s
  | CNot p=>b <- evalC p s ;; Ok (negb b) end.
Fixpoint evalArgs es s := match es with
  | []=>Ok [] | e::es=>v <- evalE e s ;; vs <- evalArgs es s ;; Ok (v::vs) end.
Definition setLoc s x v := State (heap s) (fun y=>if Nat.eqb y x then v else locals s y).
Definition setHeap s m := State m (locals s).
Fixpoint setLocs s xs vs := match xs with
  | []=>s | x::xs=>setLocs (setLoc s x (hd (W 0) vs)) xs (tl vs) end.
Fixpoint lookup p f : option fundecl := match p with
  | []=>None | (g,fd)::p=>if String.eqb f g then Some fd else lookup p f end.
Inductive signal := Normal | Broke | Returned : list word -> signal.
Definition retVal r := match r with Returned vs=>vs | _=>[] end.
Definition localsInit vs x := nth x vs (W 0).
Definition invoke p (k : stmt -> state -> result (signal * state)) f vs s : result (list word * state) :=
  match lookup p f with
  | None=>Error (NoFunction f)
  | Some fd=>r <- k (body fd) (State (heap s) (localsInit vs)) ;;
      let '(r,t):=r in Ok (retVal r,State (heap t) (locals s))
  end.
Fixpoint copy64 m d di s si n := match n with
  | O=>m | Datatypes.S n=>copy64 (set64 m d di (getD (W 0) (words m s) (U si))) d
      (add di (W 1)) s (add si (W 1)) n end.
Fixpoint copy8w m d di bs si n := match n with
  | O=>m | Datatypes.S n=>copy8w (set64 m d di (W (UB (getD (B 0) bs (U si))))) d
      (add di (W 1)) bs (add si (W 1)) n end.
Fixpoint scanTail (bs : list byte) (classes : list byte) (i e : Z) : Z := match bs with
  | []=>i
  | b::bs=>if i <? e then
      if Z.eqb (UB (getD (B 0) classes (UB b))) 0 then scanTail bs classes (i+1) e else i
      else i end.
Definition scanN bs classes i e := scanTail (skipZ bs i) classes i e.
Definition bound {A} i (xs : list A) := U i <? Z.of_nat (List.length xs).
Definition blockBound {A} i n (xs : list A) := U i + U n <=? Z.of_nat (List.length xs).

Fixpoint step (p : program) (k : stmt -> state -> result (signal * state)) (c : stmt) (s : state)
    : result (signal * state) :=
  match c with
  | Skip=>Ok (Normal,s)
  | Assign x e=>v <- evalE e s ;; Ok (Normal,setLoc s x v)
  | St8 a i e=>j <- evalE i s ;; v <- evalE e s ;;
      if bound j (bytes (heap s) a) then Ok (Normal,setHeap s (set8 (heap s) a j v)) else Error OutOfBounds
  | St64 a i e=>j <- evalE i s ;; v <- evalE e s ;;
      if bound j (words (heap s) (tier0 a)) then Ok (Normal,setHeap s (set64 (heap s) (tier0 a) j v)) else Error OutOfBounds
  | Seq a b=>r <- step p k a s ;; let '(r,t):=r in match r with Normal=>step p k b t | _=>Ok (r,t) end
  | Ite c a b=>v <- evalC c s ;; if v then step p k a s else step p k b s
  | While c a=>v <- evalC c s ;; if v then
      r <- step p k a s ;; let '(r,t):=r in match r with
      | Normal=>k (While c a) t | Broke=>Ok (Normal,t) | Returned vs=>Ok (Returned vs,t) end
      else Ok (Normal,s)
  | Break=>Ok (Broke,s)
  | Return es=>vs <- evalArgs es s ;; Ok (Returned vs,s)
  | Call xs f args=>vs <- evalArgs args s ;; r <- invoke p k f vs s ;; let '(rs,t):=r in Ok (Normal,setLocs t xs rs)
  | Stop e=>v <- evalE e s ;; Error (Aborted v)
  | GSet g e=>v <- evalE e s ;; Ok (Normal,setHeap s (setGlobal (heap s) g v))
  | St64T a t i e=>u <- evalE t s ;; j <- evalE i s ;; v <- evalE e s ;;
      if bound j (words (heap s) (tierA a u)) then Ok (Normal,setHeap s (set64 (heap s) (tierA a u) j v)) else Error OutOfBounds
  | Copy64 d di a si n=>da <- evalWarr d s ;; i <- evalE di s ;; sa <- evalWarr a s ;;
      j <- evalE si s ;; v <- evalE n s ;;
      if blockBound i v (words (heap s) da) && blockBound j v (words (heap s) sa)
      then Ok (Normal,setHeap s (copy64 (heap s) da i sa j (Z.to_nat (U v)))) else Error OutOfBounds
  | Copy8W d di a si n=>da <- evalWarr d s ;; i <- evalE di s ;; j <- evalE si s ;; v <- evalE n s ;;
      if blockBound i v (words (heap s) da) && blockBound j v (src8 (heap s) a)
      then Ok (Normal,setHeap s (copy8w (heap s) da i (src8 (heap s) a) j (Z.to_nat (U v)))) else Error OutOfBounds
  | Scan8 x a i e classes=>vi <- evalE i s ;; ve <- evalE e s ;;
      if (U vi <=? U ve) && (U ve <=? Z.of_nat (List.length (src8 (heap s) a)))
      then Ok (Normal,setLoc s x (W (scanN (src8 (heap s) a) classes (U vi) (U ve)))) else Error OutOfBounds
  | St32T a t i e=>u <- evalE t s ;; j <- evalE i s ;; v <- evalE e s ;;
      if U j/2 <? Z.of_nat (List.length (words (heap s) (tierA a u)))
      then Ok (Normal,setHeap s (set32 (heap s) (tierA a u) j v)) else Error OutOfBounds
  end.
Fixpoint exec p fuel c s := match fuel with
  | O=>Error OutOfFuel | Datatypes.S n=>step p (exec p n) c s end.
Definition run p fuel f vs m :=
  r <- invoke p (exec p fuel) f vs (State m (localsInit [])) ;;
  let '(vs,s):=r in Ok (vs,heap s).

Lemma getZ_nat A (xs : list A) n : getZ xs (Z.of_nat n) = nth_error xs n.
Proof.
  revert n; induction xs; intro n; [destruct n; reflexivity|].
  destruct n; [reflexivity|]. cbn [getZ nth_error].
  rewrite Nat2Z.inj_succ.
  replace (Z.eqb (Z.succ (Z.of_nat n)) 0) with false by (symmetry; apply Z.eqb_neq; lia).
  replace (Z.ltb 0 (Z.succ (Z.of_nat n))) with true by (symmetry; apply Z.ltb_lt; lia). replace (Z.succ (Z.of_nat n)-1) with (Z.of_nat n) by lia. apply IHxs.
Qed.
Lemma evalC_short_circuit_false p q s : evalC p s = Ok false -> evalC (CAnd p q) s = Ok false.
Proof. intro H; cbn [evalC]; rewrite H; reflexivity. Qed.
Lemma evalC_short_circuit_true p q s : evalC p s = Ok true -> evalC (COr p q) s = Ok true.
Proof. intro H; cbn [evalC]; rewrite H; reflexivity. Qed.
Lemma exec_zero p c s : exec p 0 c s = Error OutOfFuel.
Proof. reflexivity. Qed.
Lemma exec_unroll p n c s : exec p (Datatypes.S n) c s = step p (exec p n) c s.
Proof. reflexivity. Qed.
End AguaL.
