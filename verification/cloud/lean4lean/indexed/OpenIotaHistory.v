(** Arbitrary suffixes of transparent definitions and opaque declarations
    above Direct. The index and context test expands transparent names.
    Opaque names may be used in typing derivations, but stay outside the
    tested expressions. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import WeakHead PureMoreTransport IndexedDecl IndexedHistory
  IndexedExtension IndexMismatch Injectivity TypedIota TypedIotaExact OpenIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition expand (dv:VDefVal) := vunfold_const (vdv_name dv) (vdv_value dv).
Definition guarded E (ok:VExpr -> Prop) :=
  forall W G P Q, VCtxWF E W G -> Forall ok G -> ok P -> ok Q ->
  VHasType E W G P prop -> VHasType E W G Q prop ->
  VIsDefEqU E W G (VApp B P) (VApp B Q) -> VIsDefEq E W G P Q prop.

Record invariant E ok : Prop := {
  valid : VEnvWF E;
  injective : DefEqInjectivity E;
  recorded : have E;
  reflects : guarded E ok
}.

Lemma initial E : venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  invariant E constant_free.
Proof.
  intro add. assert (w : vlevel_wf 1 (VLParam 0)) by exact (le_n 1).
  pose proof (VEnvDeclsWF_to_VEnvWF (IndexedHistory.history w add)) as wf.
  pose proof (indexed_injective w add) as inj.
  destruct (IndexedHistory.signature add) as [base f].
  constructor;[assumption|assumption| |].
  - split;[exact base|]. split;[exact f|]. apply (addInduct_iotas add). now left.
  - intros W G P Q ctx hg hp hq pt qt eq.
    assert (ord : venv_ordered venv_empty E) by
      (split; cbn; intros; [discriminate|contradiction]).
    exact (VIsDefEqU_of_l wf inj ctx
      (VEnvOrdered_preserve_VIsDefEqU ord (cancel w add hg ctx hp hq eq)) pt).
Qed.

Lemma carry E D : venv_ordered E D -> have E -> have D.
Proof.
  intros ord [[hB hC] [hF eq]].
  split;[constructor|split];try (apply (venv_ord_const ord);assumption).
  exact (venv_ord_defeq ord eq).
Qed.

Section Last.
Context {E ok dv D} (previous:invariant E ok) (body:VDefValWF E dv)
  (add:venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some D).
Let wf := valid previous.
Let F := venv_add_defeq D (vdef_to_defeq dv).

Lemma stable : expand dv B = B.
Proof.
  apply vunfold_const_no_const. change (nameB <> vdv_name dv).
  intro bad. pose proof (knowsB (proj1 (recorded previous))) as yes.
  rewrite bad, (ad_none add) in yes. discriminate.
Qed.

Lemma transparent : invariant F (fun e => ok (expand dv e)).
Proof.
  constructor.
  - exact (ad_wf2 wf body add).
  - exact (DefEqInjectivity_add_def wf (injective previous) body add).
  - exact (carry (ad_ord add) (recorded previous)).
  - intros W G P Q ctx hg hp hq pt qt [T eq].
    pose proof (ad_forward wf body add eq) as image.
    change (VIsDefEq E W (map (expand dv) G)
      (VApp (expand dv B) (expand dv P)) (VApp (expand dv B) (expand dv Q))
      (expand dv T)) in image.
    rewrite stable in image.
    assert (mapped : Forall ok (map (expand dv) G)) by (apply Forall_map; exact hg).
    pose proof (reflects previous (ad_forward_ctx wf body add ctx) mapped hp hq
      (ad_forward wf body add pt) (ad_forward wf body add qt) (ex_intro _ _ image)) as eq'.
    exact (VDF_trans (ad_hasType_unf wf body add ctx pt)
      (VDF_trans (ad_lift_back wf body add ctx eq')
        (VDF_symm (ad_hasType_unf wf body add ctx qt)))).
Qed.

Lemma sealed : invariant D (fun e => vexpr_no_const (vdv_name dv) e /\ ok e).
Proof.
  pose proof (VDefValWF_to_VConstantWF wf body) as ty.
  pose proof (venv_add_const_ordered _ _ _ add) as ord.
  constructor.
  - exact (@VEnvWF_add_const E _ _ _ wf ty add).
  - exact (@DefEqInjectivity_add_const E _ _ _ wf (injective previous) ty add).
  - exact (carry ord (recorded previous)).
  - intros W G P Q ctx hg [np hp] [nq hq] pt qt eq.
    assert (transport : forall x, vexpr_no_const (vdv_name dv) x /\ ok x ->
      expand dv x = x /\ ok (expand dv x)).
    { intros x [free okx]. unfold expand. rewrite (vunfold_const_no_const _ free). auto. }
    assert (mapped : map (expand dv) G = G /\ Forall (fun e => ok (expand dv e)) G).
    { clear -hg transport. induction hg as [|a g h z [ih all]];[split;constructor|].
      destruct (transport a h) as [same good]. split;[cbn; now rewrite same,ih|now constructor]. }
    destruct mapped as [same all].
    pose proof (venv_add_defeq_ordered D (vdef_to_defeq dv)) as extra.
    assert (ctx' : VCtxWF F W G).
    { clear -ctx extra. induction G as [|a g ih];[exact I|].
      destruct ctx as [c t]. split;[exact (ih c)|exact (VEnvOrdered_preserve_VIsType extra t)]. }
    pose proof (reflects transparent ctx' all (proj2 (transport P (conj np hp)))
      (proj2 (transport Q (conj nq hq))) (VEnvOrdered_preserve_VHasType extra pt)
      (VEnvOrdered_preserve_VHasType extra qt) (VEnvOrdered_preserve_VIsDefEqU extra eq)) as test.
    pose proof (ad_forward wf body add test) as out.
    unfold expand in same.
    rewrite same, (vunfold_const_no_const _ np), (vunfold_const_no_const _ nq) in out.
    exact (VEnvOrdered_preserve_VIsDefEq ord out).
Qed.
End Last.

Definition first := VDInduct (decl false 1 (VLParam 0)).
Definition ordinary d :=
  match d with VDDef _ | VDOpaque _ | VDExample _ => True | _ => False end.

Fixpoint allowed (ds:list VDecl) (e:VExpr) :=
  match ds with
  | [] => constant_free e
  | VDDef dv :: tail => allowed tail (expand dv e)
  | VDOpaque dv :: tail => vexpr_no_const (vdv_name dv) e /\ allowed tail e
  | _ :: tail => allowed tail e
  end.

Theorem admitted ds : Forall ordinary ds -> forall E,
  VEnvDeclsWF (ds ++ [first]) E -> invariant E (allowed ds).
Proof.
  induction 1 as [|d ds shape _ ih]; intros A h; cbn [app] in h.
  - inversion h; subst.
    match goal with old : VEnvDeclsWF [] _ |- _ => inversion old; subst end.
    unfold first in *.
    match goal with a : VDeclWF _ _ _ |- _ => inversion a; subst end.
    apply initial. assumption.
  - inversion h; subst.
    match goal with old : VEnvDeclsWF _ _ |- _ => pose proof (ih _ old) as known end.
    destruct d;try contradiction;
      match goal with a : VDeclWF _ _ _ |- _ => inversion a; subst end.
    + eapply transparent; eassumption.
    + eapply sealed; eassumption.
    + exact known.
Qed.

Theorem computes {E ok W G v M m i p T} :
  invariant E ok -> VCtxWF E W G -> Forall ok G -> ok i -> ok p ->
  VHasType E W G (direct v M m i (VApp C p)) T ->
  VIsDefEq E W G i p prop /\
  VIsDefEq E W G (direct v M m i (VApp C p)) (VApp m p) T.
Proof.
  intros state ctx hg hi hp ty.
  destruct (required (valid state) (injective state) (recorded state) ctx ty)
    as (it & pt & eq).
  pose proof (VDF_symm (reflects state ctx hg hp hi pt it eq)) as same.
  split;[exact same|].
  exact (TypedIota.field (valid state) (injective state) (recorded state)
    ctx ty (ex_intro _ _ same)).
Qed.

Theorem open_call {E W G v M m i p T} :
  venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  VCtxWF E W G -> Forall constant_free G -> constant_free i -> constant_free p ->
  VHasType E W G (direct v M m i (VApp C p)) T ->
  VIsDefEq E W G (direct v M m i (VApp C p)) (VApp m p) T.
Proof.
  intros add ctx hg hi hp ty. exact (proj2 (computes (initial add) ctx hg hi hp ty)).
Qed.

Print Assumptions initial.
Print Assumptions carry.
Print Assumptions stable.
Print Assumptions transparent.
Print Assumptions sealed.
Print Assumptions admitted.
Print Assumptions computes.
Print Assumptions open_call.
