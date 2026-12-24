(** The generated dual family cannot acquire a product type at a
    selector. Certificate-based history transport, with no restriction
    on the open context or the selector. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace IndexedDecl IndexedHistory IndexedDelta IndexedExtension
  Singleton SingletonStep SingletonBridge PrefixMatchRead PrefixMatchReplay
  PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchAlias PrefixMatchStream PrefixMatchDelta
  FamilyHead FamilyBlocks LimitDecl LimitHistory LimitTelescope LimitDependent LimitGate
  TwinHead TwinTyped BodyChecks DecisionRigidBase DecisionRigidSteps.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section History.
Variable n : name.
Hypothesis distinct : n <> IndexedDecl.nameF.

Lemma block E F f : ready n E ->
  VDeclWF E (VDInduct (projected f)) F -> ready n F.
Proof.
  intros st step. inversion step;subst.
  pose proof (proj1 (VDeclWF_wf (good st) step)) as wf.
  destruct f as [[]|].
  - exact (scheduled st wf (adds_induct ltac:(eassumption))
      (hidden_schedule (good st) ltac:(eassumption))).
  - exact (@indexed n E F false 1 (VLParam 0) distinct st (le_n 1) ltac:(assumption)).
  - exact (@indexed n E F true 0 VLZero distinct st I ltac:(assumption)).
  - exact (scheduled st wf (adds_induct ltac:(eassumption)) (dual_schedule (good st) step)).
Qed.

Lemma plain E F d : ready n E -> basic d -> VDeclWF E d F -> ready n F.
Proof.
  intros st shape step. destruct step;try contradiction.
  - exact (constant_step st H H0).
  - exact (definition_step st H H0).
  - exact (constant_step st (VDefValWF_to_VConstantWF (good st) H) H0).
  - exact st.
Qed.

Theorem invariant env : chunks env -> forall tr E, scan env = Some tr ->
  VEnvDeclsWF tr E -> ready n E.
Proof.
  induction 1 as [|f ds h ih|ds s c ps ty e h ih];intros tr E parsed hist.
  - injection parsed as <-. inversion hist;subst. apply start.
  - rewrite block_read in parsed. destruct (scan ds) as [ts|];[|discriminate].
    injection parsed as <-. inversion hist;subst.
    eapply block;[eapply ih;[reflexivity|eassumption]|eassumption].
  - assert (kind : width (entry s c ps ty e) = PrefixMatchRead.plain) by (destruct s;reflexivity).
    cbn [scan] in parsed. rewrite kind in parsed.
    destruct (read_plain (entry s c ps ty e)) as [d|] eqn:a;[|discriminate].
    destruct (scan ds) as [ts|];[|discriminate]. injection parsed as <-.
    inversion hist;subst.
    eapply plain;[eapply ih;[reflexivity|eassumption]|exact (simple a)|eassumption].
Qed.
End History.

Definition untouched n tr :=
  forallb (fun d => match vdf_lhs d with
    | VConst m _ => negb (name_eqb n m) | _ => true end) (flat_map equations tr).

Lemma clear_name n tr E : VEnvDeclsWF tr E -> untouched n tr = true -> undefined E n.
Proof.
  intros hist free d ls hit eq.
  pose proof (proj1 (proj2 (effects (reconstruct hist)) d) hit) as mem.
  unfold untouched in free. rewrite forallb_forall in free.
  specialize (free d mem). rewrite eq,name_eqb_refl in free. discriminate.
Qed.

Theorem opaque_head env tr E n : n <> IndexedDecl.nameF ->
  chunks env -> certified env tr E -> untouched n tr = true ->
  forall us, disjoint E (VConst n us).
Proof.
  intros neq formed state free.
  pose proof (PrefixMatchBridge.history state) as hist.
  exact (family (invariant neq formed (parsed state) hist) (clear_name hist free)).
Qed.

Section Result.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let base := proj1 (TwinHead.recorded formed state (eq_refl : find_decl nameF ds = Some small)).

Lemma opaque_B : forall us, disjoint E (VConst nameB us).
Proof.
  apply (opaque_head (n:=nameB) (tr:=tr) ltac:(discriminate) formed state).
  pose proof (parsed state) as eq.
  change (untouched nameB (match Some tr with Some ts => ts | None => [] end) = true).
  rewrite <- eq. reflexivity.
Qed.

Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Theorem no_pi v i A C :
  ~ VIsDefEqU E U G (VApp (B v) i) (VForallE A C).
Proof. exact (@opaque_B [v] _ _ i A C ctx). Qed.

Theorem no_lambda v i A body :
  ~ VHasType E U G (VLam A body) (VApp (B v) i).
Proof.
  intro h. destruct (VHasType_lam_inv wf ctx h) as [[u a] [C t]].
  exact (no_pi (VIsDefEq_uniqU wf inj ctx h (VHasType_lam a t))).
Qed.

Theorem no_apply v i f x T : VHasType E U G f (VApp (B v) i) ->
  ~ VHasType E U G (VApp f x) T.
Proof.
  intros h hit. destruct (VHasType_app_inv wf ctx hit) as [A [C [ft _]]].
  exact (no_pi (VIsDefEq_uniqU wf inj ctx h ft)).
Qed.

Theorem no_leaf_app b v x T : ~ VHasType E U G (VApp (leaf b v) x) T.
Proof.
  intro h. destruct (VHasType_app_inv wf ctx h) as [A [C [ft _]]].
  assert (ok : vlevel_wf U v).
  { destruct b;destruct (VHasType_const_inv wf ctx ft) as [ci [_ [lv _]]];exact (Forall_inv lv). }
  exact (no_apply (constructor_type base b ok) h).
Qed.
End Result.

Print Assumptions block.
Print Assumptions plain.
Print Assumptions invariant.
Print Assumptions clear_name.
Print Assumptions opaque_head.
Print Assumptions opaque_B.
Print Assumptions no_pi.
Print Assumptions no_lambda.
Print Assumptions no_apply.
Print Assumptions no_leaf_app.
