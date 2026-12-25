(** Lower bounds inside a single first-round reply class.
    Count separated pairs with multiplicity. A query that separates
    at most one pair can pay for at most one required distinction. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine DepthFloor FlatFixed.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.

Definition separates (x:list nat) (p:VLevel*VLevel) :=
  negb (val x (fst p) =? val x (snd p)).

Definition one H ps :=
  forall x,Forall (fun v=>v<=H) x -> length (filter (separates x) ps)<=1.

Definition witness h k d xs rs (p:VLevel*VLevel) :=
  vlevel_wf (width h k) (fst p) /\ depth (fst p)<=d /\ total h k (fst p) /\
  answer xs (fst p)=rs /\
  vlevel_wf (width h k) (snd p) /\ depth (snd p)<=d /\ ~total h k (snd p) /\
  answer xs (snd p)=rs.

Fixpoint score (qs:list (list nat)) ps :=
  match qs with
  | [] => 0
  | x::rest => length (filter (separates x) ps) + score rest ps
  end.

Lemma ceiling H ps qs : one H ps -> bounded H qs -> score qs ps<=length qs.
Proof.
  intros limit safe. induction safe as [|x qs fit safe ih];[apply le_n|].
  cbn [score length]. specialize (limit x fit). lia.
Qed.

Lemma more qs p ps : score qs ps<=score qs (p::ps) /\
  (answer qs (fst p)<>answer qs (snd p) -> score qs ps<score qs (p::ps)).
Proof.
  induction qs as [|x qs [le lt]].
  - split;[apply le_n|intro diff;exfalso;apply diff;reflexivity].
  - cbn [score filter separates answer map]. unfold separates.
    destruct (Nat.eqb_spec (val x (fst p)) (val x (snd p))) as [eq|ne].
    + cbn [negb]. split;[lia|]. intro diff.
      assert (answer qs (fst p)<>answer qs (snd p)).
      { intro same. apply diff. unfold answer in same. now rewrite eq,same. }
      specialize (lt H). lia.
    + cbn [negb length]. split;[lia|intro;lia].
Qed.

Lemma distinct qs ps :
  (forall p,In p ps -> answer qs (fst p)<>answer qs (snd p)) ->
  length ps<=score qs ps.
Proof.
  induction ps as [|p ps ih];intro sep;[apply Nat.le_0_l|].
  specialize (ih (fun q m=>sep q (or_intror m))).
  pose proof (proj2 (more qs p ps) (sep p (or_introl eq_refl))). cbn [length]. lia.
Qed.

Theorem path h k d D H (P:VLevel->Prop) xs (ys:list nat->list (list nat))
    (read:list nat->list nat->bool) rs ps :
  d<=D -> (forall u,depth u=D -> P u) ->
  bounded H (ys rs) ->
  (forall u,vlevel_wf (width h k) u -> P u ->
    let r:=answer xs u in read r (answer (ys r) u)=true <-> total h k u) ->
  Forall (witness h k d xs rs) ps -> one H ps ->
  length ps<=length (ys rs).
Proof.
  intros room inc safe ok all limit.
  apply Nat.le_trans with (score (ys rs) ps);[|exact (ceiling limit safe)].
  apply distinct. intros p mem same. apply Forall_forall with (x:=p) in all;[|assumption].
  destruct all as (wu & du & yes & left & wv & dv & no & right).
  assert (test:forall u,vlevel_wf (width h k) u -> depth u<=d -> answer xs u=rs ->
    (read rs (answer (ys rs) u)=true <-> total h k u)).
  { intros u wf dep reply.
    specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (@inc _ (DepthFloor.pad_depth (Nat.le_trans _ _ _ dep room)))).
    cbv zeta in ok. now rewrite !FlatFixed.pad,reply,(@DepthFloor.pad_total h k D u wf) in ok. }
  apply no. apply (test _ wv dv right). rewrite <-same. now apply (test _ wu du left).
Qed.

Theorem fourteen D H n (P:VLevel->Prop) xs (ys:list nat->list (list nat))
    (read:list nat->list nat->bool) rs ps :
  6<=D -> (forall u,depth u=D -> P u) ->
  (forall r,length xs+length (ys r)<=n /\ bounded H (ys r)) ->
  (forall u,vlevel_wf (width 1 2) u -> P u ->
    let r:=answer xs u in read r (answer (ys r) u)=true <-> total 1 2 u) ->
  3<=length xs -> length ps=11 -> Forall (witness 1 2 6 xs rs) ps -> one H ps ->
  14<=n.
Proof.
  intros room inc budget ok count size all limit. destruct (budget rs) as [len safe].
  pose proof (@path 1 2 6 D H P xs ys read rs ps room inc safe ok all limit). lia.
Qed.

Print Assumptions ceiling.
Print Assumptions more.
Print Assumptions distinct.
Print Assumptions path.
Print Assumptions fourteen.
