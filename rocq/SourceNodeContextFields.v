(** Field and telescope steps of the exact node-context induction.
    Reduction preserves hereditary leaves; fresh and cached container
    parameters restrict to the actual ancestor prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity MajorPreparation
  SourceFrame SourceClaims SourceVariableBindings SourceOpenBindings ParameterContextBridge SourceSpines
  NestedPosDeriv NestedContextPrefix SourcePosTree SourceStackBindings SourceNodeBindingMotive SourceNodeContextMotive.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeContextFields.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(root:list Expr).
Variable rhoOf:list NestHole->nat->V.
Local Abbreviation cval:=(em_cval model).
Local Abbreviation Ready:=(SourceNodeContextMotive.Ready cval env phi ctx root rhoOf).
Hypothesis root_ready:Ready[].
Hypothesis root_depth:length root=hiAt ctx 0.
Hypothesis normal:forall d e w,opWhnf ops env d e=ret w->SourceClaims.Red env model phi d e w.
Theorem reduced:forall prog d e w ts,opWhnf ops env d e=ret w->
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d w ts->SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d e ts.
Proof.
  intros prog d e w ts run ih ready vars size bound known framed depth prefix.
  destruct(normal d e w run framed)as[frame[leaves rest]].
  apply(ih ready vars size bound);[exact(SourceVariableBindings.known_sub vars e w leaves known)|exact frame|exact depth|exact prefix].
Qed.
Theorem opened:forall prog d a b ts,
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog(S d)(instantiate1 b(EFVar d a)0)ts->
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d(EForall a b)ts.
Proof.
  intros prog d a b ts ih ready vars size bound known framed depth prefix;subst d.
  change(SourceVariableBindings.Known vars(EApp a b))in known.
  apply SourceVariableBindings.known_app in known as[ka kb].
  destruct(ParameterContextBridge.frame_pi_parts _ _ _ framed)as[fa[sb[bb lb]]].
  apply(ih ready(vars++[EFVar(length vars)a])).
  - rewrite length_app;cbn[length];lia.
  - apply SourceOpenBindings.snoc;assumption.
  - apply SourceVariableBindings.known_instantiate;
      [apply SourceVariableBindings.known_append;exact kb|apply SourceOpenBindings.append_var;exact ka].
  - apply SourceFrame.frame_open;assumption.
  - lia.
  - rewrite SourceNodeBindingMotive.firstn_snoc by exact depth;exact prefix.
Qed.
Theorem telescope:forall prog d a b left right,
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d a left->
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog(S d)(instantiate1 b(EFVar d a)0)right->
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d(EForall a b)(left++right).
Proof.
  intros prog d a b left right field body ready vars size bound known framed depth prefix.
  apply SourceNodeContextMotive.append.
  - apply(field ready vars size bound).
    + change(SourceVariableBindings.Known vars(EApp a b))in known;exact(proj1(proj1(SourceVariableBindings.known_app vars a b)known)).
    + exact(proj1(ParameterContextBridge.frame_pi_parts d a b framed)).
    + exact depth.
    + exact prefix.
  - exact(opened prog d a b right body ready vars size bound known framed depth prefix).
Qed.
Theorem container:forall prog active d w n us np grp ts,
  (active=prog\/active=[])->
  (forall x,In x(firstn np(getAppArgs w))->bvarBound x=0 /\fvarRange x<=hiAt ctx(length active))->
  (forall x,In x(firstn np(getAppArgs w))->SourceFrame.WScoped(hiAt ctx(length active))x)->
  SourceNodeContextMotive.Frame cval env phi ctx root rhoOf active(firstn np(getAppArgs w))ts->
  SourceNodeContextMotive.Field cval env phi ctx root rhoOf prog d w[node prog active(mkNestKey n us(firstn np(getAppArgs w)))grp ts].
Proof.
  intros prog active d w n us np grp ts reset scopes framed ih ready vars size bound known frame depth prefix.
  set(ds:=firstn np(getAppArgs w)).
  pose proof(SourceNodeBindingMotive.active_prefix ctx root prog active vars root_depth reset prefix)as actual.
  set(hi:=hiAt ctx(length active)).
  assert(inside:hi<=length vars)by(unfold hi;rewrite size;destruct reset as[-> | ->];[exact depth|unfold hiAt in *;cbn[length];lia]).
  assert(bindings:SourceOpenBindings.Bound(SourceStackBindings.vars ctx root active)).
  { rewrite <-actual;exact(NestedContextPrefix.bindings vars hi bound). }
  assert(params:Forall(SourceVariableBindings.Known(SourceStackBindings.vars ctx root active))ds).
  { apply Forall_forall;intros x member;rewrite <-actual;apply NestedContextPrefix.known;[|exact(framed x member)].
    apply(SourceVariableBindings.known_sub vars w x);[|exact known].
    rewrite <-(mkAppN_getApp w);apply SourceSpines.arg_sub.
    rewrite <-(firstn_skipn np(getAppArgs w));apply in_or_app;left;exact member. }
  assert(frames:Forall(SourceFrame.Frame(length(SourceStackBindings.vars ctx root active)))ds).
  { apply Forall_forall;intros x member;apply(SourceVariableBindings.known_frame _ x).
    - intros i ty found;destruct(bindings i(EFVar i ty)found)as[ty'[equal[typed rest]]];inversion equal;subst;exact typed.
    - exact(proj1(Forall_forall _ _)params x member).
    - exact(proj1(scopes x member)). }
  assert(active_ready:Ready active).
  { destruct reset as[-> | ->];assumption. }
  apply SourceNodeContextMotive.node;[exact active_ready|exact(ih active_ready bindings params frames)].
Qed.
End Fields.
End SourceNodeContextFields.
Print Assumptions SourceNodeContextFields.container.
