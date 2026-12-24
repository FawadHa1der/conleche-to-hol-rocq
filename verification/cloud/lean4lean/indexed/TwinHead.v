(** Reflect both universe equivalence and argument conversion through
    the two-constructor indexed family at arbitrary instances. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace Singleton SingletonStep SingletonBridge PrefixMatchRead PrefixMatchReplay
  PrefixMatch PrefixMatchBridge PrefixMatchInst PrefixMatchAlias PrefixMatchStream PrefixMatchDelta
  FamilyHead FamilyBlocks LimitDecl LimitHistory LimitTelescope LimitDependent LimitGate
  TwinHeadCore TwinHeadSchedule.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition generated := VDInduct (decl VLZero).
Local Abbreviation status := (ready nameB).

Lemma block_case P E F f : status P E ->
  VDeclWF E (VDInduct (projected f)) F ->
  status (VDInduct (projected f) = generated \/ P) F.
Proof.
  intros st step. inversion step; subst.
  pose proof (proj1 (VDeclWF_wf (good st) step)) as wf.
  destruct f as [[]|].
  - eapply weaken.
    + exact (scheduled st wf (adds_induct ltac:(eassumption))
        (hidden_schedule (good st) ltac:(eassumption))).
    + intros [bad|p]; [discriminate|auto].
  - eapply weaken.
    + exact (@indexed nameB P E F false 1 (VLParam 0) st (le_n 1) ltac:(assumption)).
    + intros [bad|p]; [discriminate|exact p].
  - eapply weaken.
    + exact (@indexed nameB P E F true 0 VLZero st I ltac:(assumption)).
    + intros [bad|p]; [discriminate|exact p].
  - eapply weaken.
    + exact (scheduled st wf (adds_induct ltac:(eassumption))
        (dual_schedule (good st) step)).
    + intros [_|p]; [left|auto]. split.
      * exists bVal. split; [now left|reflexivity].
      * intros df us [<-|[<-|[]]]; discriminate.
Qed.

Lemma supported P E F d :
  status P E -> basic d -> VDeclWF E d F -> status (d = generated \/ P) F.
Proof.
  intros st shape step. eapply weaken with (P:=P).
  - destruct step;try contradiction.
    + eapply weaken; [exact (constant_step st H H0)|auto].
    + exact (definition_step st H H0).
    + eapply weaken; [exact (constant_step st (VDefValWF_to_VConstantWF (good st) H) H0)|auto].
    + exact st.
  - intros [->|p];[contradiction|exact p].
Qed.

Theorem history_ready ds : chunks ds -> forall tr E, scan ds = Some tr ->
  VEnvDeclsWF tr E -> status (In generated tr) E.
Proof.
  induction 1 as [|f ds h ih|ds s n ps ty e h ih]; intros tr E parsed hist.
  - injection parsed as <-. inversion hist;subst. constructor.
    + exact VEnvWF_empty.
    + exact empty_injectivity.
    + intros i j. exact (@neutral _ _ i j (PatternParamsFor_empty empty_injectivity)).
    + contradiction.
  - rewrite block_read in parsed. destruct (scan ds) as [ts|]; [|discriminate].
    injection parsed as <-. inversion hist;subst.
    eapply block_case; [eapply ih; [reflexivity|eassumption]|eassumption].
  - assert (kind : width (entry s n ps ty e) = plain) by (destruct s;reflexivity).
    cbn [scan] in parsed. rewrite kind in parsed.
    destruct (read_plain (entry s n ps ty e)) as [d|] eqn:a; [|discriminate].
    destruct (scan ds) as [ts|]; [|discriminate]. injection parsed as <-.
    inversion hist;subst.
    eapply supported; [eapply ih; [reflexivity|eassumption]|exact (simple a)|eassumption].
Qed.

Lemma locate ds : chunks ds -> forall tr, scan ds = Some tr ->
  In small ds -> In generated tr.
Proof.
  induction 1 as [|f ds h ih|ds s n ps ty e h ih]; intros tr ok m; [contradiction| |].
  - rewrite block_read in ok. destruct (scan ds) as [ts|]; [|discriminate].
    injection ok as <-. apply in_app_iff in m. destruct m as [p|p].
    + left. destruct f as [[]|];try reflexivity;
        repeat (destruct p as [p|p];[discriminate|]);contradiction.
    + right. exact (ih _ eq_refl p).
  - assert (kind : width (entry s n ps ty e) = plain) by (destruct s;reflexivity).
    cbn [scan] in ok. rewrite kind in ok.
    destruct (read_plain (entry s n ps ty e)); [|discriminate].
    destruct (scan ds) as [ts|];[|discriminate]. injection ok as <-.
    destruct m as [bad|p]; [destruct s;discriminate|].
    right. exact (ih _ eq_refl p).
Qed.

Section Result.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E)
  (hit:find_decl nameF ds = Some small).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Theorem recorded :
  Base E /\ venv_constants E nameF = Some (vcv_const (recVal VLZero)) /\
  (forall df, In df (vid_iotas (decl VLZero)) -> venv_defeqs E df).
Proof.
  pose proof (locate formed (parsed state) (proj1 (lookup hit))) as m.
  destruct (effects (reconstruct (PrefixMatchBridge.history state))) as [cons eq].
  split;[constructor|split].
  - apply (proj2 (cons bVal)).
    apply in_flat_map. exists generated. split; [assumption|now left].
  - apply (proj2 (cons lVal)).
    apply in_flat_map. exists generated. split; [assumption|right;now left].
  - apply (proj2 (cons rVal)).
    apply in_flat_map. exists generated. split; [assumption|right;right;now left].
  - apply (proj2 (cons (recVal VLZero))).
    apply in_flat_map. exists generated. split; [assumption|right;right;right;now left].
  - intros df h. apply (proj2 (eq _)). apply in_flat_map. exists generated. auto.
Qed.

Theorem uniform_family : uniform E nameB.
Proof.
  pose proof (history_ready formed (parsed state) (PrefixMatchBridge.history state)) as st.
  destruct (saved st (locate formed (parsed state) (proj1 (lookup hit)))) as [_ [_ h]]. exact h.
Qed.

Theorem cancel v : rigid E (B v).
Proof. exact (TwinHeadCore.cancel (@uniform_family [v] [v])). Qed.

Theorem across {W G v w x y u} :
  VCtxWF E W G ->
  VIsDefEq E W G (VApp (B v) x) (VApp (B w) y) (VSort u) ->
  vlevel_equiv v w /\ VIsDefEqU E W G x y.
Proof.
  intros ctx eq.
  destruct (@uniform_family [v] [w] W G x y u ctx eq) as [[A h] arg].
  split; [|exact arg].
  destruct (VHasType_const_inv wf ctx (VIsDefEq_refl_l h)) as [_ [_ [pv _]]].
  destruct (VHasType_const_inv wf ctx (VIsDefEq_refl_r h)) as [_ [_ [pw _]]].
  pose proof (knowsB (proj1 recorded)) as have.
  pose proof (VIsDefEq_uniqU wf inj ctx (@family_type E have W v (Forall_inv pv) G) h) as left.
  pose proof (VIsDefEq_uniqU wf inj ctx h (@family_type E have W w (Forall_inv pw) G)) as right.
  pose proof (VIsDefEqU_trans wf inj ctx left right) as products.
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx products)) as [d dom].
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx (ex_intro _ _ dom))) as [s levels].
  exact (defeq_sort_inv inj ctx (ex_intro _ _ levels)).
Qed.
End Result.

Print Assumptions block_case.
Print Assumptions supported.
Print Assumptions history_ready.
Print Assumptions locate.
Print Assumptions recorded.
Print Assumptions uniform_family.
Print Assumptions cancel.
Print Assumptions across.
