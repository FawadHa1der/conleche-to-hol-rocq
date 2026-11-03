(** Infer-only hereditary claims through actual de Bruijn substitution.
    Together with OpenSyntaxFacts this supplies the source application's
    opened-body/argument substitution step. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics IOGrade.
Set Implicit Arguments.
Module IOSubstitution.
Lemma conj_iff : forall A B C D : Prop, (A <-> B) -> (C <-> D) -> ((A /\ C) <-> (B /\ D)).
Proof. tauto. Qed.
Section Claims.
Context {V : Type} `{ST : SetTheory V}.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Local Notation MemIO := (IOGrade.IOMem cval env phi).
Local Notation HeredIO := (IOGrade.IOHered cval env phi).
Local Notation RelIO := (IOGrade.IORel cval env phi).
Lemma mem_ext : forall T rho rho' v,
  (forall i, rho i=rho' i) -> (MemIO T rho v <-> MemIO T rho' v).
Proof.
  intros T rho rho' v he; unfold IOGrade.IOMem.
  rewrite (WellDenoted_ext cval env phi T he),(interp_ext cval env phi T he); reflexivity.
Qed.
Lemma hered_ext : forall T rho rho' v,
  (forall i, rho i=rho' i) -> (HeredIO T rho v <-> HeredIO T rho' v).
Proof.
  induction T; intros rho rho' v he; cbn [IOGrade.IOHered]; try reflexivity.
  rewrite (WellDenoted_ext cval env phi T1 he),(interp_ext cval env phi T1 he).
  apply conj_iff; [reflexivity|].
  apply conj_iff; [reflexivity|].
  apply conj_iff; [reflexivity|].
  apply conj_iff; [reflexivity|].
  assert (hi : forall x v', RelIO T2 (push x rho) v' <-> RelIO T2 (push x rho') v').
  { intros x v'; unfold IOGrade.IORel.
    assert (hp : forall i, push x rho i=push x rho' i) by (intros [|i]; simpl; auto).
    rewrite (@mem_ext T2 (push x rho) (push x rho') v' hp),(IHT2 _ _ _ hp); reflexivity. }
  split; intros h x hx; [apply (proj1 (hi x _))|apply (proj2 (hi x _))]; exact (h x hx).
Qed.
Lemma rel_ext : forall T rho rho' v,
  (forall i, rho i=rho' i) -> (RelIO T rho v <-> RelIO T rho' v).
Proof.
  intros T rho rho' v he; unfold IOGrade.IORel.
  rewrite (@mem_ext T rho rho' v he),(@hered_ext T rho rho' v he); reflexivity.
Qed.
Lemma mem_inst : forall T a k rho v,
  WellDenoted cval env phi (shiftE k 0 rho) a ->
  (MemIO (inst T a k) rho v <->
    MemIO T (instE (interp cval env phi (shiftE k 0 rho) a) k rho) v).
Proof.
  intros T a k rho v ha; unfold IOGrade.IOMem.
  rewrite (WellDenoted_inst cval env phi T a k rho ha),interp_inst; reflexivity.
Qed.
Theorem rel_inst : forall T a k rho v,
  WellDenoted cval env phi (shiftE k 0 rho) a ->
  RelIO T (instE (interp cval env phi (shiftE k 0 rho) a) k rho) v ->
  RelIO (inst T a k) rho v.
Proof.
  induction T; intros a k rho v ha [hp|[hm|hh]];
    try (left; exact hp);
    try (right; left; apply (proj2 (@mem_inst _ a k rho v ha)); exact hm);
    cbn [IOGrade.IOHered] in hh; try contradiction.
  destruct hh as [hw [ht [hgraph [hwitness hbody]]]].
  right; right; cbn [inst IOGrade.IOHered].
  rewrite (WellDenoted_inst cval env phi T1 a k rho ha),interp_inst.
  split; [exact hw|split; [exact ht|split; [exact hgraph|split; [exact hwitness|]]]].
  intros x hx.
  assert (ha' : WellDenoted cval env phi (shiftE (S k) 0 (push x rho)) a).
  { eapply WellDenoted_ext; [|exact ha]; intro i; apply shiftE_succ_push. }
  apply (IHT2 a (S k) (push x rho) (app v x) ha').
  assert (he : forall i,
    push x (instE (interp cval env phi (shiftE k 0 rho) a) k rho) i =
    instE (interp cval env phi (shiftE (S k) 0 (push x rho)) a) (S k) (push x rho) i).
  { intro i; rewrite (interp_ext cval env phi a (shiftE_succ_push k x rho)); apply push_instE. }
  apply (proj1 (@rel_ext T2 _ _ (app v x) he)); exact (hbody x hx).
Qed.
Theorem rel_inst0 : forall T a rho v,
  WellDenoted cval env phi rho a ->
  RelIO T (push (interp cval env phi rho a) rho) v -> RelIO (inst0 T a) rho v.
Proof.
  intros T a rho v ha hrel; unfold inst0; apply rel_inst.
  - eapply WellDenoted_ext; [|exact ha]; intro i; apply shiftE_zero.
  - assert (he : forall i, push (interp cval env phi rho a) rho i =
      instE (interp cval env phi (shiftE 0 0 rho) a) 0 rho i).
    { intro i; rewrite (interp_ext cval env phi a (shiftE_zero rho)); symmetry; apply instE_zero. }
    apply (proj1 (@rel_ext T _ _ v he)); exact hrel.
Qed.
Theorem app_rel : forall A B f a rho,
  WellDenoted cval env phi rho (EApp f a) ->
  RelIO (EForall A B) rho (interp cval env phi rho f) ->
  RelIO (inst0 B a) rho (interp cval env phi rho (EApp f a)).
Proof.
  intros A B f a rho [hwf [hwa [p [D [E [hf [ha [hp hD]]]]]]]] hr.
  cbn [interp]; apply rel_inst0; [exact hwa|].
  eapply IOGrade.rel_slot; [exact hr|exact hf|exact ha].
Qed.
Theorem app_member_or_point : forall A B f a rho,
  WellDenoted cval env phi rho (EApp f a) ->
  (interp cval env phi rho f=pt \/ MemIO (EForall A B) rho (interp cval env phi rho f)) ->
  interp cval env phi rho (EApp f a)=pt \/
    MemIO (inst0 B a) rho (interp cval env phi rho (EApp f a)).
Proof.
  intros A B f a rho [hwf [hwa [p [D [E [hf [ha [hp hD]]]]]]]] hr.
  cbn [interp].
  destruct (classic_em (interp cval env phi rho f=pt)) as [he|hn].
  - left; rewrite he; apply app_pt.
  - destruct hr as [he|hm]; [contradiction|].
    right.
    assert (ha0 : WellDenoted cval env phi (shiftE 0 0 rho) a).
    { eapply WellDenoted_ext; [|exact hwa]; intro i; apply shiftE_zero. }
    unfold inst0; apply (proj2 (@mem_inst B a 0 rho _ ha0)).
    assert (he : forall i, push (interp cval env phi rho a) rho i =
      instE (interp cval env phi (shiftE 0 0 rho) a) 0 rho i).
    { intro i; rewrite (interp_ext cval env phi a (shiftE_zero rho)); symmetry; apply instE_zero. }
    apply (proj1 (@mem_ext B _ _ _ he)).
    eapply IOGrade.mem_slot; [exact hm|exact hn|exact hf|exact ha].
Qed.
End Claims.
End IOSubstitution.
Print Assumptions IOSubstitution.rel_inst.
Print Assumptions IOSubstitution.rel_inst0.
Print Assumptions IOSubstitution.app_rel.
