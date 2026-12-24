(** The dual block need not occupy any prescribed position. Its mere
    presence in a validated chunked history forces its declarations
    to survive and prevents definition rules for the bare family head. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream FamilyBlocks LimitDecl LimitHistory
  LimitTelescope LimitDependent LimitGate TwinHead TwinTyped BodyChecks SwitchTyping
  DecisionChurch DLeafAlgebra DLeafSimple DLeafDecide Arrows LabelledProgram Universal.
From Joint Require TwinHeadCore TwinHeadSchedule DecisionRigid DecisionRigidBase
  DecisionRigidSteps TwinSpectrumOpen MotiveDeclExact DLeafExact DLeafPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require MixedLookup.

Theorem certify env tr E :
  chunks env -> scan env = Some tr -> VEnvDeclsWF tr E -> certified env tr E.
Proof.
  intros formed parsed hist. constructor;try assumption.
  exact (TwinHeadSchedule.inj (TwinHead.history_ready formed parsed hist)).
Qed.

Lemma sibling env : chunks env -> In small env -> In indB env.
Proof.
  intros formed mem.
  destruct (MixedLookup.from_block formed mem) as [bad|[f [sub eq]]];[contradiction|].
  destruct f as [[]|];try discriminate.
  apply sub. right;right;right;now left.
Qed.

Theorem family_lookup env tr E : chunks env -> In small env -> certified env tr E ->
  find_decl nameB env = Some indB.
Proof.
  intros formed mem state.
  exact (MixedLookup.present (no_shadow (proj1 (proj2 (PrefixMatchBridge.recover state))))
    (sibling formed mem)).
Qed.

Lemma split_names (xs ys : list name) : NoDup (xs++ys) ->
  NoDup ys /\ (forall n, In n xs -> In n ys -> False).
Proof.
  induction xs as [|x xs ih];intro nd.
  - split;[exact nd|contradiction].
  - inversion nd as [|? ? absent tail];subst. destruct (ih tail) as [good dis].
    split;[exact good|]. intros n [<-|mem] hit.
    + apply absent,in_app_iff. now right.
    + exact (dis _ mem hit).
Qed.

Definition names d := map vcv_name (constants d).

Lemma owner tr n d e : NoDup (map vcv_name (flat_map constants tr)) ->
  In d tr -> In e tr -> In n (names d) -> In n (names e) -> d=e.
Proof.
  assert (listed : forall t c, In c t -> In n (names c) ->
    In n (map vcv_name (flat_map constants t))).
  { intros t c mem inside. unfold names in inside.
    apply in_map_iff in inside as [v [<- listed]].
    apply in_map,in_flat_map. exists c. auto. }
  induction tr as [|h tr ih];[contradiction|].
  cbn [flat_map]. rewrite map_app. intros nd hd he a b.
  destruct (split_names nd) as [uniq split].
  destruct hd as [<-|hd],he as [<-|he];try reflexivity.
  - exfalso. exact (split n a (listed _ _ he b)).
  - exfalso. exact (split n b (listed _ _ hd a)).
  - exact (ih uniq hd he a b).
Qed.

Lemma shapes env : chunks env -> forall tr, scan env = Some tr ->
  Forall (fun d => basic d \/ exists f, d = VDInduct (projected f)) tr.
Proof.
  induction 1 as [|f ds _ ih|ds s n ps ty e _ ih];intros tr parsed.
  - injection parsed as <-. constructor.
  - rewrite PrefixMatchDelta.block_read in parsed. destruct (scan ds) as [ts|];[|discriminate].
    injection parsed as <-. constructor;[right;now exists f|exact (ih _ eq_refl)].
  - assert (kind : width (entry s n ps ty e) = PrefixMatchRead.plain) by (destruct s;reflexivity).
    cbn [scan] in parsed. rewrite kind in parsed.
    destruct (read_plain (entry s n ps ty e)) as [d|] eqn:a;[|discriminate].
    destruct (scan ds) as [ts|];[|discriminate]. injection parsed as <-.
    constructor;[left;exact (simple a)|exact (ih _ eq_refl)].
Qed.

Theorem no_definition env tr E :
  chunks env -> In small env -> certified env tr E -> FamilyHead.undefined E nameB.
Proof.
  intros formed mem state d ls present eq.
  pose proof (reconstruct (PrefixMatchBridge.history state)) as rec.
  pose proof (proj1 (proj2 (effects rec) _) present) as hit.
  apply in_flat_map in hit as [c [found rule]].
  pose proof (shapes formed (parsed state)) as blocks.
  rewrite Forall_forall in blocks. destruct (blocks _ found) as [ordinary|[f ->]].
  - destruct c as [|v| | | | |];try contradiction.
    destruct rule as [<-|[]].
    assert (has : In nameB (names (VDDef v))).
    { left. now injection eq. }
    pose proof (TwinHead.locate formed (parsed state) mem) as other.
    pose proof (@owner tr nameB _ _ (replay_unique rec) found other has (or_introl eq_refl)) as bad.
    discriminate.
  - destruct f as [[]|];repeat (destruct rule as [<-|rule];[discriminate|]);contradiction.
Qed.

Print Assumptions certify.
Print Assumptions sibling.
Print Assumptions family_lookup.
Print Assumptions owner.
Print Assumptions shapes.
Print Assumptions no_definition.
