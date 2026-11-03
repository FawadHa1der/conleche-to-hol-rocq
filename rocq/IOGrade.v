(** The infer-only grade's hereditary claim, on the closed bound-variable
    readings used by OpenTyping. It is deliberately weaker than ordinary
    membership at lambdas, and keeps the source term's neutral-head clause. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping CoreCertificates.
Set Implicit Arguments.
Module IOGrade.
Section Claims.
Context {V : Type} `{ST : SetTheory V}.
Variable (cval : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Definition IOMem T rho v := WellDenoted cval env phi rho T /\
  IsTy (interp cval env phi rho T) /\ v ∈ˢ interp cval env phi rho T.
Fixpoint IOHered T rho v : Prop := match T with
  | EForall A B =>
    WellDenoted cval env phi rho A /\ IsTy (interp cval env phi rho A) /\
    (exists B', v ∈ˢ piSet (interp cval env phi rho A) B') /\
    (exists x, x ∈ˢ interp cval env phi rho A /\ app v x <> pt) /\
    forall x, x ∈ˢ interp cval env phi rho A ->
      app v x = pt \/ IOMem B (push x rho) (app v x) \/ IOHered B (push x rho) (app v x)
  | _ => False end.
Definition IORel T rho v := v=pt \/ IOMem T rho v \/ IOHered T rho v.
Definition OpenIORel d T rho v := IORel (OpenTyping.readAt d T) rho v.
Definition OpenIORelN d e T rho v := OpenIORel d T rho v /\
  (CoreCertificates.ioNeutral e = true -> v=pt \/ IOMem (OpenTyping.readAt d T) rho v).
Lemma hered_forall : forall A B rho v,
  IOHered (EForall A B) rho v <->
    WellDenoted cval env phi rho A /\ IsTy (interp cval env phi rho A) /\
    (exists B', v ∈ˢ piSet (interp cval env phi rho A) B') /\
    (exists x, x ∈ˢ interp cval env phi rho A /\ app v x <> pt) /\
    forall x, x ∈ˢ interp cval env phi rho A -> IORel B (push x rho) (app v x).
Proof. reflexivity. Qed.
Lemma hered_shape : forall T rho v, IOHered T rho v -> exists A B, T=EForall A B.
Proof. intros T rho v h; destruct T; try contradiction; eauto. Qed.
Lemma hered_ne_point : forall T rho v, IOHered T rho v -> v <> pt.
Proof.
  intros T rho v h; destruct (@hered_shape T rho v h) as [A [B ->]].
  destruct h as [_ [_ [_ [[x [hx hne]] _]]]]. intro he; rewrite he,app_pt in hne; contradiction.
Qed.
Lemma rel_non_pi : forall T rho v,
  (forall A B, T <> EForall A B) -> IORel T rho v -> v=pt \/ IOMem T rho v.
Proof.
  intros T rho v hnp [hp|[hm|hh]]; auto.
  destruct (@hered_shape T rho v hh) as [A [B he]]; exfalso; exact (hnp A B he).
Qed.
Lemma neutral_nonpoint_mem : forall d e T rho v,
  OpenIORelN d e T rho v -> CoreCertificates.ioNeutral e = true -> v <> pt ->
  IOMem (OpenTyping.readAt d T) rho v.
Proof. intros d e T rho v [_ h] hn hp; specialize (h hn); tauto. Qed.
Lemma open_point : forall d e T rho, OpenIORelN d e T rho pt.
Proof. intros; split; [left|intro; left]; reflexivity. Qed.
Lemma open_of_mem : forall d e T rho v,
  IOMem (OpenTyping.readAt d T) rho v -> OpenIORelN d e T rho v.
Proof. intros; split; [right; left|intro; right]; assumption. Qed.
Lemma hered_slot : forall A B rho f a p D E,
  IOHered (EForall A B) rho f -> f ∈ˢ piR p D E -> a ∈ˢ D ->
  IORel B (push a rho) (app f a).
Proof.
  intros A B rho f a p D E hh hf ha.
  pose proof (@hered_ne_point (EForall A B) rho f hh) as hn.
  destruct hh as [hw [ht [[B' hgraph] [hwitness hbody]]]].
  destruct p.
  - exfalso; apply hn; exact (eq_pt_of_mem_piR_true hf).
  - pose proof (piSet_dom_unique hgraph hf) as he; apply hbody; now rewrite he.
Qed.
Lemma mem_slot : forall A B rho f a p D E,
  IOMem (EForall A B) rho f -> f <> pt -> f ∈ˢ piR p D E -> a ∈ˢ D ->
  IOMem B (push a rho) (app f a).
Proof.
  intros A B rho f a p D E [hw [ht hf]] hn hslot ha.
  assert (haA : a ∈ˢ interp cval env phi rho A).
  { eapply SpineModel.slot_domain; [exact hf|exact hn|]; eauto 8. }
  cbn [WellDenoted] in hw; destruct hw as [hwA [hA [hwB hB]]].
  split; [apply hwB; exact haA|split; [apply hB; exact haA|]].
  exact (@app_mem_piV V ST _ f a _ hf haA).
Qed.
Lemma rel_slot : forall A B rho f a p D E,
  IORel (EForall A B) rho f -> f ∈ˢ piR p D E -> a ∈ˢ D ->
  IORel B (push a rho) (app f a).
Proof.
  intros A B rho f a p D E hrel hf ha.
  destruct (classic_em (f=pt)) as [->|hn]; [left; apply app_pt|].
  destruct hrel as [hp|[hm|hh]]; [contradiction| |].
  - right; left; eapply mem_slot; eauto.
  - eapply hered_slot; eauto.
Qed.
Lemma lam_rel : forall A body B rho,
  WellDenoted cval env phi rho (ELam A body) ->
  (forall x, x ∈ˢ interp cval env phi rho A ->
    IORel B (push x rho) (interp cval env phi (push x rho) body)) ->
  IORel (EForall A B) rho (interp cval env phi rho (ELam A body)).
Proof.
  intros A body B rho hw hb.
  cbn [WellDenoted] in hw; destruct hw as [hwA [hA [hwBody [C [hC hCT]]]]].
  cbn [interp].
  destruct (classic_em (lamV (interp cval env phi rho A)
    (fun x => interp cval env phi (push x rho) body) = pt)) as [hp|hn].
  - left; exact hp.
  - right; right; cbn [IOHered]; split; [exact hwA|split; [exact hA|]].
    split.
    + exists C; apply mem_piSet_of_mem_piV; [apply lamV_mem; assumption|exact hn].
    + split.
      * destruct (classic_em (exists x, x ∈ˢ interp cval env phi rho A /\
          interp cval env phi (push x rho) body <> pt)) as [[x [hx hne]]|hno].
        -- exists x; split; [exact hx|now rewrite (@app_lamV V ST _ _ _ hx)].
        -- exfalso; apply hn; apply lamV_eq_pt; intros x hx.
           destruct (classic_em (interp cval env phi (push x rho) body=pt)) as [he|hne];
             [exact he|exfalso; apply hno; exists x; auto].
      * intros x hx; rewrite (@app_lamV V ST _ _ _ hx); exact (hb x hx).
Qed.
Lemma open_hered_forall : forall d A B rho v,
  BlockPositivity.fvarRange B <= d -> BlockPositivity.bvarBound B <= 1 ->
  IOHered (OpenTyping.readAt d (EForall A B)) rho v <->
    WellDenoted cval env phi rho (OpenTyping.readAt d A) /\
    IsTy (interp cval env phi rho (OpenTyping.readAt d A)) /\
    (exists B', v ∈ˢ piSet (interp cval env phi rho (OpenTyping.readAt d A)) B') /\
    (exists x, x ∈ˢ interp cval env phi rho (OpenTyping.readAt d A) /\ app v x <> pt) /\
    forall x, x ∈ˢ interp cval env phi rho (OpenTyping.readAt d A) ->
      OpenIORel (S d) (BlockInstallation.instantiate1 B (EFVar d A) 0) (push x rho) (app v x).
Proof.
  intros d A B rho v hf hb; unfold OpenIORel,OpenTyping.readAt.
  rewrite (OpenSyntaxFacts.closeN_open_binder B d A 0 hf hb); reflexivity.
Qed.
End Claims.
Section Reduction.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (Gamma : list Expr).
Lemma mem_red : forall T T' rho v,
  RedSem m phi Gamma T T' -> Sat (em_cval m) env phi Gamma rho ->
  IOMem (em_cval m) env phi T rho v -> IOMem (em_cval m) env phi T' rho v.
Proof.
  intros T T' rho v hr hs [hw [ht hv]].
  destruct (hr rho hs hw (IsTy_ne_pt ht)) as [hw' he].
  split; [exact hw'|rewrite <-he; auto].
Qed.
Lemma rel_red : forall T T' rho v,
  RedSem m phi Gamma T T' -> Sat (em_cval m) env phi Gamma rho ->
  (forall A B, T=EForall A B -> T'=T) ->
  IORel (em_cval m) env phi T rho v -> IORel (em_cval m) env phi T' rho v.
Proof.
  intros T T' rho v hr hs rigid [hp|[hm|hh]]; [left; exact hp| |].
  - right; left; eapply mem_red; eauto.
  - destruct (@hered_shape V ST (em_cval m) env phi T rho v hh) as [A [B he]]. rewrite (rigid A B he); right; right; exact hh.
Qed.
End Reduction.
End IOGrade.
Print Assumptions IOGrade.rel_slot.
Print Assumptions IOGrade.open_hered_forall.
Print Assumptions IOGrade.rel_red.
