(** Exact opening/closing facts for the upstream annotated-free-variable
    representation. These facts translate source open telescopes back to
    closed syntax; they do not interpret EFVar through the legacy pt case. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity.
Import ListNotations.
Unset Implicit Arguments.
Module OpenSyntaxFacts.
Import BlockInstallation BlockPositivity.
Lemma instantiate1_resolves : forall env e v d,
  constsResolve env e = true -> constsResolve env v = true ->
  constsResolve env (instantiate1 e v d) = true.
Proof.
  intros env e; induction e; intros v d he hv; simpl in *; try exact he.
  - destruct (n =? d); [exact hv|destruct (d <? n); reflexivity].
  - apply andb_true_iff in he as [ha hb]; rewrite (IHe1 v d ha hv),(IHe2 v d hb hv); reflexivity.
  - apply andb_true_iff in he as [ha hb]; rewrite (IHe1 v d ha hv),(IHe2 v (S d) hb hv); reflexivity.
  - apply andb_true_iff in he as [ha hb]; rewrite (IHe1 v d ha hv),(IHe2 v (S d) hb hv); reflexivity.
  - apply andb_true_iff in he as [hab hc]; apply andb_true_iff in hab as [ha hb].
    rewrite (IHe1 v d ha hv),(IHe2 v d hb hv),(IHe3 v (S d) hc hv); reflexivity.
  - apply andb_true_iff in he as [hn hx]; rewrite hn,(IHe v d hx hv); reflexivity.
Qed.
Theorem openPisAtFvars_vars : forall n e d fvs body,
  openPisAtFvars n e d = Some (fvs,body) ->
  length fvs = n /\ forall i x, nth_error fvs i = Some x -> exists ty, x = EFVar (d+i) ty.
Proof.
  induction n as [|n IH]; intros e d fvs body h; simpl in h.
  - inversion h; subst. split; [reflexivity|intros [|i] x hx; discriminate].
  - destruct e; try discriminate.
    destruct (openPisAtFvars n (instantiate1 e2 (EFVar d e1) 0) (S d)) as [[xs rest]|] eqn:ho; simpl in h; try discriminate.
    inversion h; subst fvs body. destruct (IH _ _ _ _ ho) as [hl hi]. split; [simpl; congruence|].
    intros [|i] x hx; simpl in hx.
    + inversion hx; subst x. exists e1. replace (d+0) with d by lia; reflexivity.
    + destruct (hi i x hx) as [ty ->]. exists ty. f_equal; lia.
Qed.
Theorem openPisAtFvars_resolves : forall n env e d fvs body,
  constsResolve env e = true -> openPisAtFvars n e d = Some (fvs,body) ->
  (forall x, In x fvs -> constsResolve env x = true) /\ constsResolve env body = true.
Proof.
  induction n as [|n IH]; intros env e d fvs body he h; simpl in h.
  - inversion h; subst. split; [intros x hx; contradiction|exact he].
  - destruct e; try discriminate. simpl in he; apply andb_true_iff in he as [ha hb].
    destruct (openPisAtFvars n (instantiate1 e2 (EFVar d e1) 0) (S d)) as [[xs rest]|] eqn:ho; simpl in h; try discriminate.
    inversion h; subst fvs body.
    destruct (IH env _ _ _ _ (instantiate1_resolves env e2 (EFVar d e1) 0 hb ha) ho) as [hx hr].
    split; [intros x [<-|hxs]; [exact ha|apply hx; exact hxs]|exact hr].
Qed.
Lemma fvarRange_instantiate1_bound : forall e v d bound,
  fvarRange e <= bound -> fvarRange v <= bound -> fvarRange (instantiate1 e v d) <= bound.
Proof.
  induction e; intros v d bound he hv; simpl in *; try assumption; try lia.
  - destruct (n =? d); [exact hv|destruct (d <? n); simpl; lia].
  - apply Nat.max_lub; [apply IHe1|apply IHe2]; lia.
  - apply Nat.max_lub; [apply IHe1|apply IHe2]; lia.
  - apply Nat.max_lub; [apply IHe1|apply IHe2]; lia.
  - apply Nat.max_lub; [apply Nat.max_lub; [apply IHe1|apply IHe2]|apply IHe3]; lia.
  - apply IHe; assumption.
Qed.
Lemma fvarRange_instantiate1 : forall e v d,
  fvarRange (instantiate1 e v d) <= Nat.max (fvarRange e) (fvarRange v).
Proof. intros; apply fvarRange_instantiate1_bound; lia. Qed.
Lemma bvarBound_instantiate1 : forall e v d,
  bvarBound v = 0 -> bvarBound e <= S d -> bvarBound (instantiate1 e v d) <= d.
Proof.
  induction e; intros v d hv he; simpl in *; try lia.
  - destruct (n =? d) eqn:hn.
    + rewrite hv; lia.
    + apply Nat.eqb_neq in hn. destruct (d <? n) eqn:hd; simpl; [apply Nat.ltb_lt in hd|apply Nat.ltb_ge in hd]; lia.
  - specialize (IHe1 v d hv); specialize (IHe2 v d hv); lia.
  - specialize (IHe1 v d hv); specialize (IHe2 v (S d) hv); lia.
  - specialize (IHe1 v d hv); specialize (IHe2 v (S d) hv); lia.
  - specialize (IHe1 v d hv); specialize (IHe2 v d hv); specialize (IHe3 v (S d) hv); lia.
  - apply IHe; assumption.
Qed.
Lemma abstract1_instantiate1_fresh : forall e d ty k,
  fvarRange e <= d -> bvarBound e <= S k ->
  abstract1 (instantiate1 e (EFVar d ty) k) d k = e.
Proof.
  induction e; intros d ty k hf hb; simpl in *; try reflexivity.
  - destruct (n =? k) eqn:hn.
    + apply Nat.eqb_eq in hn; subst. simpl; rewrite Nat.eqb_refl; reflexivity.
    + apply Nat.eqb_neq in hn. destruct (k <? n) eqn:hk; [apply Nat.ltb_lt in hk; lia|reflexivity].
  - assert (hn : (n =? d) = false) by (apply Nat.eqb_neq; lia). rewrite hn; reflexivity.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2|apply IHe3]; lia.
  - f_equal; apply IHe; assumption.
Qed.
Theorem open_close_telescope : forall n e d fvs body,
  fvarRange e <= d -> bvarBound e = 0 ->
  openPisAtFvars n e d = Some (fvs,body) ->
  closeTelescope (map fvarTypeD fvs) d body = e.
Proof.
  induction n as [|n IH]; intros e d fvs body hf hb h; simpl in h.
  - inversion h; reflexivity.
  - destruct e; try discriminate. simpl in hf,hb.
    destruct (openPisAtFvars n (instantiate1 e2 (EFVar d e1) 0) (S d)) as [[xs rest]|] eqn:ho; simpl in h; try discriminate.
    inversion h; subst fvs body. simpl.
    assert (hfv : fvarRange (instantiate1 e2 (EFVar d e1) 0) <= S d).
    { pose proof (fvarRange_instantiate1 e2 (EFVar d e1) 0); simpl in *; lia. }
    assert (hbv : bvarBound (instantiate1 e2 (EFVar d e1) 0) = 0).
    { pose proof (bvarBound_instantiate1 e2 (EFVar d e1) 0 eq_refl ltac:(lia)); lia. }
    rewrite (IH _ _ _ _ hfv hbv ho). f_equal. apply abstract1_instantiate1_fresh; lia.
Qed.
(** Closing source free variables agrees with entering an actual binder.
    This is the representation equation used by the depth-indexed semantic
    bridge; no denotation is assigned to an unconverted EFVar node. *)
Theorem closeN_open_binder : forall e d ty k,
  fvarRange e <= d -> bvarBound e <= S k ->
  closeN (S d) k (instantiate1 e (EFVar d ty) k) = closeN d (S k) e.
Proof.
  induction e; intros d ty k hf hb; simpl in *; try reflexivity.
  - destruct (n =? k) eqn:hn.
    + apply Nat.eqb_eq in hn; subst; simpl. f_equal; lia.
    + apply Nat.eqb_neq in hn; destruct (k <? n) eqn:hk; [apply Nat.ltb_lt in hk; lia|reflexivity].
  - f_equal; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2|apply IHe3]; lia.
  - f_equal; apply IHe; assumption.
Qed.
Theorem closeN_add : forall e d n k,
  fvarRange e <= d -> bvarBound e <= k ->
  closeN (d+n) k e = liftN n k (closeN d k e).
Proof.
  induction e; intros d amount k hf hb; simpl in *; try reflexivity.
  - assert (hk : (n <? k) = true) by (apply Nat.ltb_lt; lia). rewrite hk; reflexivity.
  - assert (hk : (k + (d-1-n) <? k) = false) by (apply Nat.ltb_ge; lia).
    rewrite hk. f_equal; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2|apply IHe3]; lia.
  - f_equal; apply IHe; assumption.
Qed.
Theorem closeN_abstract1 : forall e d k,
  fvarRange e <= S d ->
  closeN d (S k) (abstract1 e d k) = closeN (S d) k e.
Proof.
  induction e; intros d k hf; simpl in *; try reflexivity.
  - destruct (n =? d) eqn:he.
    + apply Nat.eqb_eq in he; subst. simpl. f_equal; lia.
    + apply Nat.eqb_neq in he. simpl. f_equal; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2|apply IHe3]; lia.
  - f_equal; apply IHe; assumption.
Qed.
Theorem openPisAtFvars_scoped : forall n e d fvs body,
  fvarRange e <= d -> bvarBound e = 0 ->
  openPisAtFvars n e d = Some (fvs,body) ->
  fvarRange body <= d+n /\ bvarBound body = 0 /\
  forall i x, nth_error fvs i = Some x ->
    fvarRange (fvarTypeD x) <= d+i /\ bvarBound (fvarTypeD x) = 0.
Proof.
  induction n as [|n IH]; intros e d fvs body hf hb h; simpl in h.
  - inversion h; subst. split; [lia|split; [exact hb|intros [|i] x hx; discriminate]].
  - destruct e; try discriminate. simpl in hf,hb.
    destruct (openPisAtFvars n (instantiate1 e2 (EFVar d e1) 0) (S d)) as [[xs rest]|] eqn:ho; simpl in h; try discriminate.
    inversion h; subst fvs body.
    assert (hfv : fvarRange (instantiate1 e2 (EFVar d e1) 0) <= S d).
    { apply fvarRange_instantiate1_bound; simpl; lia. }
    assert (hbv : bvarBound (instantiate1 e2 (EFVar d e1) 0) = 0).
    { pose proof (bvarBound_instantiate1 e2 (EFVar d e1) 0 eq_refl ltac:(lia)); lia. }
    destruct (IH _ _ _ _ hfv hbv ho) as [hr [hb' hs]].
    split; [lia|split; [exact hb'|]].
    intros [|i] x hx; simpl in hx.
    + inversion hx; subst x; simpl; split; lia.
    + specialize (hs i x hx); split; lia.
Qed.
Lemma closeN_shift_cursor : forall e d amount k,
  bvarBound e <= k ->
  closeN d (k+amount) e = liftN amount k (closeN d k e).
Proof.
  induction e; intros d amount k hb; simpl in *; try reflexivity.
  - assert (hk : (n <? k) = true) by (apply Nat.ltb_lt; lia). rewrite hk; reflexivity.
  - assert (hk : (k+(d-1-n) <? k) = false) by (apply Nat.ltb_ge; lia).
    rewrite hk. f_equal; lia.
  - f_equal; [apply (IHe1 d amount k)|apply (IHe2 d amount k)]; lia.
  - f_equal; [apply (IHe1 d amount k)|apply (IHe2 d amount (S k))]; lia.
  - f_equal; [apply (IHe1 d amount k)|apply (IHe2 d amount (S k))]; lia.
  - f_equal; [apply (IHe1 d amount k)|apply (IHe2 d amount k)|apply (IHe3 d amount (S k))]; lia.
  - f_equal; apply IHe; assumption.
Qed.
(** Exact source substitution translates to capture-avoiding substitution in
    the closed syntax. This bridges application/let inference and beta. *)
Theorem closeN_instantiate1 : forall e v d k,
  fvarRange e <= d -> bvarBound e <= S k -> bvarBound v = 0 ->
  closeN d k (instantiate1 e v k) = inst (closeN d (S k) e) (closeN d 0 v) k.
Proof.
  induction e; intros v d k hf hb hv; simpl in *; try reflexivity.
  - destruct (n =? k) eqn:hn.
    + apply Nat.eqb_eq in hn; subst.
      assert (hk : (k <? k) = false) by (apply Nat.ltb_ge; lia).
      rewrite hk. apply (closeN_shift_cursor v d k 0); lia.
    + apply Nat.eqb_neq in hn.
      assert (hk : (n <? k) = true) by (apply Nat.ltb_lt; lia).
      assert (hkn : (k <? n) = false) by (apply Nat.ltb_ge; lia).
      rewrite hk,hkn; reflexivity.
  - change (EBVar (k+(d-1-n)) =
      (if S (k+(d-1-n)) <? k then EBVar (S (k+(d-1-n)))
       else if S (k+(d-1-n)) =? k then liftN k 0 (closeN d 0 v)
       else EBVar (S (k+(d-1-n))-1))).
    assert (hlo : (S (k+(d-1-n)) <? k) = false) by (apply Nat.ltb_ge; lia).
    assert (heq : (S (k+(d-1-n)) =? k) = false) by (apply Nat.eqb_neq; lia).
    rewrite hlo,heq. f_equal; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2]; lia.
  - f_equal; [apply IHe1|apply IHe2|apply IHe3]; lia.
  - f_equal; apply IHe; assumption.
Qed.
Lemma substGo_defined : forall ks us n,
  length ks = length us -> Name_mem n ks = true ->
  UniverseCompare.substGo ks us n = Level_subst_go ks us n.
Proof.
  induction ks as [|k ks IH]; intros [|u us] n hl hn; simpl in *; try discriminate.
  destruct (Name_eqb k n) eqn:hk; [reflexivity|].
  apply IH; [lia|].
  assert (hnk : Name_eqb n k = false).
  { apply Name_eqb_neq; intro he; subst; rewrite Name_eqb_refl in hk; discriminate. }
  rewrite hnk in hn; exact hn.
Qed.
Lemma levelSubst_defined : forall l ks us,
  length ks = length us -> Level_allParamsDefined ks l = true ->
  UniverseCompare.subst ks us l = Level_subst ks us l.
Proof.
  induction l; intros ks us hl hd; simpl in *; try reflexivity.
  - f_equal; apply IHl; assumption.
  - apply andb_true_iff in hd as [ha hb]; f_equal; [apply IHl1|apply IHl2]; assumption.
  - apply andb_true_iff in hd as [ha hb]; f_equal; [apply IHl1|apply IHl2]; assumption.
  - apply substGo_defined; assumption.
Qed.
Theorem instantiateLevels_defined : forall e ks us,
  length ks = length us -> allLevelParamsDefined ks e = true ->
  instantiateLevels ks us e = instL ks us e.
Proof.
  induction e; intros ks us hl hd; simpl in *; try reflexivity.
  - f_equal; apply IHe; assumption.
  - f_equal; apply levelSubst_defined; assumption.
  - f_equal; apply map_ext_in; intros lev hin; apply levelSubst_defined; [exact hl|].
    apply forallb_forall with (x:=lev) in hd; assumption.
  - apply andb_true_iff in hd as [ha hb]; f_equal; [apply IHe1|apply IHe2]; assumption.
  - apply andb_true_iff in hd as [ha hb]; f_equal; [apply IHe1|apply IHe2]; assumption.
  - apply andb_true_iff in hd as [ha hb]; f_equal; [apply IHe1|apply IHe2]; assumption.
  - apply andb_true_iff in hd as [hab hc]; apply andb_true_iff in hab as [ha hb].
    f_equal; [apply IHe1|apply IHe2|apply IHe3]; assumption.
  - f_equal; apply IHe; assumption.
Qed.
Lemma hasFvar_instL : forall e ks us, hasFvar (instL ks us e) = hasFvar e.
Proof. induction e; intros; simpl; try reflexivity; try rewrite IHe; try rewrite IHe1,IHe2; try rewrite IHe3; reflexivity. Qed.
End OpenSyntaxFacts.
Print Assumptions OpenSyntaxFacts.open_close_telescope.
Print Assumptions OpenSyntaxFacts.closeN_open_binder.
