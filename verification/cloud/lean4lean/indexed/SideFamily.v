(** Two orientations of the same fourteen pairs. On the original
    orientation, the first outside coordinate is free on its line.
    Swapping Y and Z exchanges these roles. The common reference
    has no discounted winner. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel WindowCount.
From Joint Require PairTwo PairTwoLists PeakStatic PeakMachine DepthRay.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation total := PeakMachine.total.

Definition M:=VLParam 0.
Definition Y (b:bool):=VLParam (if b then 2 else 1).
Definition Z (b:bool):=VLParam (if b then 1 else 2).
Definition T:=VLParam 3.
Fixpoint add (n:nat) (x:VLevel) :=
  match n with 0=>x | S j=>VLSucc (add j x) end.
Definition win w i n x := add (if w=?i then n-1 else n) x.
Definition tall y x := VLIMax (VLIMax (add 6 (VLMax (VLMax y T) x)) y) x.

(** The winners on M, Z, TZ, ZM, TZM have indices
    0, 1, (11,2), (3,4), (5,6,7) respectively. *)
Definition level b (winner markerFloor zFloor tzFloor:nat) (raised freeM:bool) :=
  let y:=Y b in let r:=Z b in
  let m:=VLIMax (VLMax (win winner 0 2 M) (add markerFloor VLZero)) M in
  let z:=VLIMax (VLMax (win winner 1 2 r) (add zFloor VLZero)) r in
  let tz:=VLIMax (VLIMax (VLMax (VLMax (win winner 11 3 T) (win winner 2 3 r))
    (add tzFloor VLZero)) T) r in
  let zm:=VLIMax (VLIMax (VLMax (win winner 3 3 r) (win winner 4 3 M)) r) M in
  let tzm:=VLIMax (VLIMax (VLIMax (VLMax
    (VLMax (win winner 5 4 T) (win winner 6 4 r)) (win winner 7 4 M)) T) r) M in
  VLMax (if raised then VLSucc VLZero else VLZero)
   (VLMax (VLIMax (add 6 y) y)
   (VLMax (if freeM then VLZero else VLIMax T M)
   (VLMax m (VLMax z (VLMax tz (VLMax zm (VLMax tzm (VLMax (tall y M) (tall y r))))))))).

Definition base b := level b 14 5 6 6 false false.
Definition yes b i :=
  match i with
  | 8 | 9 => level b 4 5 6 6 false false
  | 10 => level b 1 6 5 6 false false
  | 12 => level b 14 5 6 6 false true
  | 13 => level b 2 6 0 5 false false
  | _ => level b i 5 6 6 false false
  end.
Definition no b i :=
  match i with
  | 8 => level b 4 5 6 6 true false
  | 9 => level b 4 6 6 6 false false
  | 10 => level b 1 6 6 6 false false
  | 13 => level b 2 6 0 6 false false
  | _ => base b
  end.
Definition pairs b := map (fun i=>(yes b i,no b i)) (seq 0 14).

Lemma count b : length (pairs b)=14.
Proof. reflexivity. Qed.

Fixpoint scoped (u:VLevel) :=
  match u with
  | VLZero=>true
  | VLSucc x=>scoped x
  | VLMax x y | VLIMax x y=>scoped x && scoped y
  | VLParam i=>i<?4
  end.

Lemma sound u : scoped u=true -> vlevel_wf 4 u.
Proof.
  induction u;cbn [scoped vlevel_wf];try tauto;try (rewrite andb_true_iff;tauto).
  now apply Nat.ltb_lt.
Qed.

(** Calculate the actual delayed replies separately for each level.
    The high-level decoder only needs a positive marker count. *)
Definition test u :=
  let rs:=PeakStatic.answer (PairTwo.first 1 2 8) u in
  PairTwoLists.result (PairTwo.choose 1 2 8 (PairTwo.price rs)) u.
Definition evidence u b := scoped u && (depth u=?6) && Bool.eqb (test u) b.
Definition check (p:VLevel*VLevel) := evidence (fst p) true && evidence (snd p) false.

Lemma computed b : forallb check (pairs b)=true.
Proof. destruct b;vm_compute;reflexivity. Qed.

Lemma decode u b : evidence u b=true ->
  vlevel_wf 4 u /\ depth u=6 /\ (total 1 2 u <-> b=true).
Proof.
  unfold evidence. rewrite !andb_true_iff,Nat.eqb_eq,Bool.eqb_true_iff.
  intros [[scope dep] result]. apply sound in scope.
  split;[exact scope|]. split;[exact dep|].
  rewrite <-result. symmetry. unfold test.
  apply PairTwo.decode;[lia|exact scope| |unfold width;lia|apply PairTwo.prices].
  exact (@DepthRay.ceiling 1 2 6 u scope ltac:(lia)).
Qed.

Theorem classify b : Forall (fun p=>
  vlevel_wf 4 (fst p) /\ depth (fst p)<=6 /\ total 1 2 (fst p) /\
  vlevel_wf 4 (snd p) /\ depth (snd p)<=6 /\ ~total 1 2 (snd p)) (pairs b).
Proof.
  apply Forall_forall. intros p mem.
  pose proof (proj1 (forallb_forall _ _) (computed b) _ mem) as hit.
  apply andb_true_iff in hit as [a c].
  destruct (decode a) as [w [d good]]. destruct (decode c) as [v [e bad]].
  split;[exact w|]. split;[lia|]. split;[now apply good|].
  split;[exact v|]. split;[lia|]. intro yes_. now apply bad in yes_.
Qed.

Print Assumptions count.
Print Assumptions sound.
Print Assumptions computed.
Print Assumptions decode.
Print Assumptions classify.
