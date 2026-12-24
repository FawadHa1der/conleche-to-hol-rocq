(** Direct plus transparent definitions. Every successful nested
    plan yields a path in LeanPort's own weak-head relation with these
    patterns. Stopping does not entail active normality. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchReplay PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchAlias
  PrefixMatchStream PrefixMatchDelta BodyTyping RunHeadDelta RunHeadReflect
  TypedIotaBridge NestedCore NestedPlan NestedReflect NestedPublic ReadSubBeta
  SafeBeta WrappedRunPattern WrappedRunSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive rules (E:VEnv) : VPatRel :=
| branch : @rules E lhs (WrappedRunPattern.rhs,VCheck_true)
| named n w T b (closed:vclosed b) :
    venv_constants E n = Some (Build_VConstant w T) ->
    venv_defeqs E (vdef_to_defeq (semantic n w T b)) ->
    @rules E (VPConst n) (VRHS_fixed b closed,VCheck_true).

Section History.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E) (hit:entries ds Direct).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let inj := safe state.
Context {U:nat} {G:list VExpr}.

Lemma preservation x y : VCtxWF E U G ->
  VWHRed E U (rules E) G x y ->
  forall T, VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  intros ctx s. induction s as [f g a _ ih|f a b _ _ ih|A b a|p r e ls env used h _];
    intros W ty.
  - exact (TypedIota.under_app wf inj ctx ih (fun _ h => h) ty).
  - exact (TypedIota.under_app wf inj ctx (fun _ h => h) ih ty).
  - exact (safe_wh_star wf inj ctx (VRTC_single (VWHR_beta G A b a)) ty).
  - destruct used as [|n w T b closed known df].
    + exact (WrappedRunSound.one formed state hit ctx
        (proj1 (shape E U G _ _) (@VWHR_extra E U pat G _ _ _ _ _ active h I)) ty).
    + destruct e as [| |n' us| | |]; try contradiction.
      destruct h as [<- [<- _]].
      destruct (VHasType_const_inv wf ctx ty) as (c & q & lv & len).
      rewrite known in q. injection q as <-.
      pose proof (@VDF_extra E U G _ ls df lv len) as eq.
      change (VIsDefEq E U G (VConst n (map (vlevel_inst ls) (vlevel_params w)))
        (vinstL ls b) (vinstL ls T)) in eq.
      change (length ls = w) in len. rewrite (map_vlevel_inst_params len) in eq.
      exact (VIsDefEq_trans_l wf inj ctx ty eq).
Qed.

Theorem typed x y T : VCtxWF E U G ->
  VWHRedS E U (rules E) G x y ->
  VHasType E U G x T -> VIsDefEq E U G x y T.
Proof.
  intros ctx s ty. induction s as [|a b _ ih step]; [exact ty|].
  exact (VDF_trans ih (preservation ctx step (VIsDefEq_refl_r ih))).
Qed.

Context {ps:list name} {d:nat}.
Definition simulation e y := forall X, read ps d e = Some X ->
  exists Y, read ps d y = Some Y /\ VWHRedS E U (rules E) G X Y.

Lemma compose e h z : simulation e h -> simulation h z -> simulation e z.
Proof.
  intros left right X r. destruct (left X r) as [H [rh p]].
  destruct (right H rh) as [Z [rz q]]. exists Z. exact (conj rz (VRTC_trans p q)).
Qed.

Lemma args xs : forall f g, simulation f g -> simulation (core_apps f xs) (core_apps g xs).
Proof.
  induction xs as [|x xs ih]; intros f g sim; [assumption|].
  apply ih. intros X r. cbn [read] in r.
  destruct (read ps d f) as [F|] eqn:a, (read ps d x) as [A|] eqn:b;try discriminate.
  injection r as <-. destruct (sim F a) as [H [c p]].
  exists (VApp H A). split; [cbn [read]; now rewrite c,b|exact (VWHRedS_app A p)].
Qed.

Lemma unfold_once x y : jump ds ps x y -> simulation x y.
Proof.
  intros [n us xs e action]. apply args.
  destruct (raw_delta action) as (c & body & ok & clear_c & val & ->).
  pose proof (proj1 (get_iff _ _ _ _ _) ok) as [find [_ [arity chk]]].
  destruct (lookup find) as [mem ->].
  destruct (transparent_rule formed clear_c (parsed state) mem) as [v [r stored]].
  destruct (concrete_body r) as (e & b & T & p & ex & tt' & ->).
  rewrite val in p. injection p as <-.
  destruct (checks_read chk) as [ls a].
  set (v := semantic (decl_name c) (length (decl_params c)) T b).
  destruct (effects (reconstruct (history state))) as [signs eqs].
  assert (df : venv_defeqs E (vdef_to_defeq v)).
  { apply (proj2 (eqs _)). apply in_flat_map. exists (VDDef v). split; [exact stored|left;reflexivity]. }
  assert (known : venv_constants E (decl_name c) = Some (Build_VConstant (length (decl_params c)) T)).
  { apply (proj2 (signs (vdv_const v))). apply in_flat_map.
    exists (VDDef v). split; [exact stored|left;reflexivity]. }
  destruct (VEnvWF_defeq_wf wf df) as (_ & _ & _ & closed & _).
  intros X rd. cbn [read] in rd. rewrite a in rd. injection rd as <-.
  exists (vinstL ls b). split.
  - rewrite instantiate_levels_correct. exact (deepen (Nat.le_0_l d) (read_subst arity a ex)).
  - exact (VRTC_single (@VWHR_extra E U (rules E) G (VPConst (decl_name c)) _ _ ls tt
      (named closed known df) (VPM_const (decl_name c) ls) I)).
Qed.

Lemma dispatch u M m i t P : simulation t (TypedIotaBridge.major P) ->
  simulation (redex u M m i t) (EApp m P).
Proof.
  intros sub X rd.
  cbn [redex ExecutableIota.call ExecutableIota.start Singleton.argument Singleton.indexed read arguments] in rd.
  destruct (vlevel_of_level ps u) as [v|], (read ps d M) as [F|];try discriminate.
  destruct (read ps d m) as [f|] eqn:a, (read ps d i) as [I'|],
    (read ps d t) as [Y|] eqn:t';try discriminate.
  injection rd as <-. destruct (sub _ t') as [Z [z p]].
  cbn [TypedIotaBridge.major read arguments] in z.
  destruct (read ps d P) as [R|] eqn:b; [|discriminate].
  injection z as <-. exists (VApp f R). split;[cbn [read];now rewrite a,b|].
  assert (maj : VIsMajorPremise (rules E) (partial [v] F f I')).
  { exists lhs. split; [eexists;exact (branch E)|].
    exists operator,ctor. split; [apply VSub_refl|].
    exists [v],(I',(f,(F,tt))). exact (VPM_var I' (VPM_var f (VPM_var F (VPM_const IndexedDecl.nameF [v])))). }
  exact (VRTC_tail (VWHRedS_major maj p)
    (@VWHR_extra E U (rules E) G lhs _ _ [v] ((I',(f,(F,tt))),(R,tt)) (branch E)
      (VPM_app (VPM_var I' (VPM_var f (VPM_var F (VPM_const IndexedDecl.nameF [v]))))
        (VPM_var R (VPM_const IndexedDecl.nameC []))) I)).
Qed.

Theorem route g e y b : plan ds ps g e y b -> simulation e y.
Proof.
  induction 1 as [e j _ _ _|e j z y b _ _ op _ ih|
    n bi A body x xs y b _ ih|u M m i t P xs y a b ok _ p _ _ q].
  - intros X r. exists X. split; [assumption|exact VRTC_rfl].
  - exact (compose (unfold_once (unfolded_jump op)) ih).
  - refine (compose _ ih).
    destruct (ArrowReader.batch n bi A body x xs) as [z [step rest]].
    exact (@raw_reads ps d E U G (rules E) _ _ (VRTC_head step rest)).
  - exact (compose (@args xs _ _ (@dispatch u M m i _ _ p)) q).
Qed.
End History.

(** No branch bound or typing on the source is needed for this path.
    The original run recovers the plan, including each nested major. *)
Theorem public ds ps g tr E d e X f y :
  chunks ds -> certified ds tr E -> entries ds Direct ->
  core_structure ds owner = false -> only ds ->
  slots g d -> read ps d e = Some X -> whnf f ds ps g e = Accept y ->
  exists Y, read ps d y = Some Y /\ forall G,
    VWHRedS E (length ps) (rules E) G X Y /\
    forall T, VCtxWF E (length ps) G -> VHasType E (length ps) G X T ->
      VIsDefEq E (length ps) G X Y T.
Proof.
  intros form state hit plain alone slots rd ok.
  destruct (proj1 (@iff_public ds ps g tr E d form state hit plain alone slots e X rd f y) ok)
    as (b & sim & _).
  destruct (@route ds tr E form state (length ps) [] ps d g e y b sim X rd)
    as [Y [ry _]].
  exists Y. split; [assumption|]. intro G.
  destruct (@route ds tr E form state (length ps) G ps d g e y b sim X rd)
    as [Z [rz step]].
  rewrite ry in rz. injection rz as <-.
  split;[exact step|]. intros T ctx ty. exact (typed form state hit ctx step ty).
Qed.

(** Inspect only the head and demanded majors. A transparent
    definition blocks normality, as does a reducible major even if
    that major eventually becomes neutral. *)
Definition named_body E n :=
  exists w T b, vclosed b /\ venv_constants E n = Some (Build_VConstant w T) /\
    venv_defeqs E (vdef_to_defeq (semantic n w T b)).

Fixpoint quiet (E:VEnv) e : Prop :=
  match e with
  | VConst n _ => ~ named_body E n
  | VApp f a => quiet E f /\ (forall A b, f <> VLam A b) /\
      forall us M m i, f = partial us M m i ->
        quiet E a /\ forall vs P, a <> cons vs P
  | _ => True
  end.

Lemma demand_iff E f :
  VIsMajorPremise (rules E) f <-> exists us M m i, f = partial us M m i.
Proof.
  rewrite <- major. split.
  - intros [p [[r used] h]]. destruct used.
    + exists lhs. split;[eexists; exact active|exact h].
    + destruct h as (a & b' & sub & _). inversion sub.
  - intros [p [[r used] h]]. destruct used. exists lhs.
    split;[eexists;exact (branch E)|exact h].
Qed.

Lemma no_step E U G e y : VWHRed E U (rules E) G e y -> ~ quiet E e.
Proof.
  induction 1 as [f g a _ ih|f a b major _ ih|A b a|p r e ls env used h _].
  - intros [q _]. exact (ih q).
  - destruct (proj1 (demand_iff E f) major) as (us & M & m & i & ->).
    intros [_ [_ q]]. exact (ih (proj1 (q us M m i eq_refl))).
  - intros [_ [q _]]. exact (q _ _ eq_refl).
  - destruct used as [|n w T b closed known df].
    + destruct (match_rule h) as (M & m & i & vs & P & -> & _).
      intros [_ [_ q]]. exact (proj2 (q ls M m i eq_refl) vs P eq_refl).
    + destruct e;try contradiction. destruct h as [<- _].
      intro q. apply q. exists w,T,b. auto.
Qed.

Theorem criterion E U G e : VWHNF E U (rules E) G e <-> quiet E e.
Proof.
  split;[|intros q y h;exact (no_step h q)].
  induction e as [i|u|n ls|f ih a jh| |];intro nf;try exact I.
  - intros (w & T & b & closed & known & df).
    exact (nf _ (@VWHR_extra E U (rules E) G (VPConst n) _ _ ls tt
      (named closed known df) (VPM_const n ls) I)).
  - split; [apply ih;intros z step;exact (nf _ (VWHR_app a step))|].
    split.
    + intros A b ->. exact (nf _ (VWHR_beta G A b a)).
    + intros us M m i ->. split.
      * apply jh. intros z step. refine (nf _ (VWHR_major _ step)).
        apply demand_iff. now exists us,M,m,i.
      * intros vs P ->.
        exact (nf _ (@VWHR_extra E U (rules E) G lhs _ _ us ((i,(m,(M,tt))),(P,tt))
          (branch E) (VPM_app (VPM_var i (VPM_var m (VPM_var M
            (VPM_const IndexedDecl.nameF us)))) (VPM_var P (VPM_const IndexedDecl.nameC vs))) I)).
Qed.

Print Assumptions preservation.
Print Assumptions typed.
Print Assumptions compose.
Print Assumptions args.
Print Assumptions unfold_once.
Print Assumptions dispatch.
Print Assumptions route.
Print Assumptions public.
Print Assumptions demand_iff.
Print Assumptions no_step.
Print Assumptions criterion.
