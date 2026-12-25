(** Two families of disjoint distinctions. A first-batch query can
    exclude pairs from either reply class, but has a joint budget.
    Charge each batch against both classes even when their first
    replies happen to coincide. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount WinnerHeight.
From Joint Require PeakStatic PeakMachine SidePack.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.

Definition evicts (u:VLevel) (x:list nat) (p:VLevel*VLevel) :=
  negb ((val x (fst p)=?val x u) && (val x (snd p)=?val x u)).

Definition losses u x ps := length (filter (evicts u x) ps).

Definition valid p :=
  vlevel_wf 4 (fst p) /\ depth (fst p)<=6 /\ total 1 2 (fst p) /\
  vlevel_wf 4 (snd p) /\ depth (snd p)<=6 /\ ~total 1 2 (snd p).

Definition stays u xs (p:VLevel*VLevel) :=
  forallb (fun x=>negb (evicts u x p)) xs.
Definition kept u xs ps := filter (stays u xs) ps.

Lemma cost u x xs ps :
  length (kept u xs ps)<=length (kept u (x::xs) ps)+losses u x ps.
Proof.
  unfold kept,losses. induction ps as [|p ps ih];[apply le_n|].
  cbn [filter]. change (stays u (x::xs) p) with (negb (evicts u x p) && stays u xs p).
  destruct (evicts u x p),(stays u xs p);cbn [negb andb length];lia.
Qed.

Lemma combined (allowed:list nat->Prop) (base:bool->VLevel) ps xs :
  Forall allowed xs ->
  (forall x,allowed x -> losses (base true) x (ps true)+losses (base false) x (ps false)<=2) ->
  length (ps true)+length (ps false)<=
    length (kept (base true) xs (ps true))+length (kept (base false) xs (ps false))+2*length xs.
Proof.
  intros all limit.
  induction all as [|x xs yes all ih].
  - assert (id:forall u pairs,kept u [] pairs=pairs).
    { intros u pairs. unfold kept. induction pairs;[reflexivity|]. cbn [filter]. now rewrite IHpairs. }
    rewrite !id. lia.
  - specialize (limit x yes).
    pose proof (cost (base true) x xs (ps true)).
    pose proof (cost (base false) x xs (ps false)). cbn [length]. lia.
Qed.

Lemma narrow (A:Type) (f g:A->bool) ps :
  length (filter f (filter g ps))<=length (filter f ps).
Proof.
  induction ps as [|p ps ih];[apply le_n|]. cbn [filter].
  destruct (g p);cbn [filter];destruct (f p);cbn [length];lia.
Qed.

Lemma agree u xs p : stays u xs p=true ->
  answer xs (fst p)=answer xs u /\ answer xs (snd p)=answer xs u.
Proof.
  induction xs as [|x xs ih];[now split|].
  change (stays u (x::xs) p) with (negb (evicts u x p) && stays u xs p).
  rewrite andb_true_iff. intros [on tail]. unfold evicts in on.
  rewrite negb_involutive,andb_true_iff,!Nat.eqb_eq in on.
  destruct on as [a b]. destruct (ih tail) as [l r].
  unfold answer in *. cbn [map]. now rewrite a,b,l,r.
Qed.

Lemma ready u xs ps : Forall valid ps ->
  Forall (SidePack.witness 1 2 6 xs (answer xs u)) (kept u xs ps).
Proof.
  rewrite !Forall_forall. intros all p mem.
  apply filter_In in mem as [m ok]. destruct (@agree u xs p ok) as [l r].
  specialize (all p m). unfold valid in all. unfold SidePack.witness.
  change (width 1 2) with 4. tauto.
Qed.

Theorem fourteen D H n (P:VLevel->Prop) xs (ys:list nat->list (list nat))
    (read:list nat->list nat->bool) (allowed:list nat->Prop)
    (base:bool->VLevel) (ps:bool->list (VLevel*VLevel)) :
  6<=D -> (forall u,depth u=D -> P u) ->
  (forall r,length xs+length (ys r)<=n /\ bounded H (ys r)) ->
  (forall u,vlevel_wf (width 1 2) u -> P u ->
    let r:=answer xs u in read r (answer (ys r) u)=true <-> total 1 2 u) ->
  Forall allowed xs ->
  (forall b,length (ps b)=14) ->
  (forall b,Forall valid (ps b)) ->
  (forall b,SidePack.one H (ps b)) ->
  (forall x,allowed x -> losses (base true) x (ps true)+losses (base false) x (ps false)<=2) ->
  14<=n.
Proof.
  intros room inc budget ok all count good single limit.
  assert (bound:forall b,length xs+length (kept (base b) xs (ps b))<=n).
  { intro b. destruct (budget (answer xs (base b))) as [len safe].
    eapply Nat.le_trans;[apply Nat.add_le_mono_l|exact len].
    apply (@SidePack.path 1 2 6 D H P xs ys read (answer xs (base b))
      (kept (base b) xs (ps b)) room inc safe ok (@ready (base b) xs (ps b) (good b))).
    intros x fit. eapply Nat.le_trans;[apply narrow|exact (single b x fit)]. }
  pose proof (@combined allowed base ps xs all limit).
  specialize (count true) as a. specialize (count false) as b.
  pose proof (bound true). pose proof (bound false). lia.
Qed.

Print Assumptions cost.
Print Assumptions combined.
Print Assumptions narrow.
Print Assumptions agree.
Print Assumptions ready.
Print Assumptions fourteen.
