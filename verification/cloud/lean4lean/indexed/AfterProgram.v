(** Matching arbitrary programs against a semantic result type.
    A successful synthesis predicts the complete conversion class
    of result types. The queried type need not be an arrow tree. *)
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
From Joint Require Import AfterWorld AfterAlgebra.

Section Programs.
Variable bit : nat -> bool.
Context {E:VEnv} (w:world E).
Let wf := well w.
Let inj := injective w.

Lemma valid G : VCtxWF E 0 (telescope bit G).
Proof.
  induction G as [|x G ih];[exact I|].
  exact (vctx_cons ih (proposition w _ (classify bit x))).
Qed.

Theorem sound G t T : typed (compatible bit) G t T ->
  VHasType E 0 (telescope bit G) (translate bit t) (val bit T).
Proof.
  intro typ. induction typ.
  - exact (@VDF_bvar E 0 _ _ _ (@at_slot bit G i T H)).
  - exact (VHasType_lam (proposition w _ (classify bit A)) IHtyp).
  - change (VHasType E 0 (telescope bit G) (translate bit f)
      (VForallE (val bit A) (val bit B))) in IHtyp1.
    pose proof (VHasType_app IHtyp1 IHtyp2) as app.
    unfold vinst0,val in app. rewrite DLeafPattern.fixed in app. exact app.
  - unfold compatible in H. unfold val. now rewrite <-H.
Qed.

Lemma recover G t :
  VExprWF E 0 (telescope bit G) (translate bit t) ->
  exists T, typed (compatible bit) G t T.
Proof.
  revert G. induction t as [i|a b ih|f jf x jx];intros G [A ty].
  - destruct (VHasType_bvar_inv wf (valid G) ty) as [B look].
    destruct (@from_slot bit G i B look) as [u hit]. exists u. exact (Arrows.lookup _ _ _ _ hit).
  - destruct (VHasType_lam_inv wf (valid G) ty) as [_ [B body]].
    destruct (ih (a::G) (ex_intro _ B body)) as [T d]. exists (arr a T). now apply introT.
  - destruct (VHasType_app_inv wf (valid G) ty) as [D [R [fn arg]]].
    destruct (jf G (ex_intro _ _ fn)) as [F d],(jx G (ex_intro _ _ arg)) as [X e].
    pose proof (VIsDefEq_uniqU wf inj (valid G) (sound d) fn) as pi.
    destruct F as [i|l r].
    + exfalso. exact (no_pi w (b:=bit i) (valid G) pi).
    + destruct (proj1 (VIsDefEqU_forallE_inv wf inj (valid G) pi)) as [u dom].
      pose proof (VDF_defeqDF (VDF_symm dom) arg) as right.
      exists r. eapply elimT;[exact d|]. eapply changeT;[exact e|].
      exact (proj1 (free w _ _ (valid G))
        (VIsDefEq_uniqU wf inj (valid G) (sound e) right)).
Qed.

Lemma synthesized G t X : DLeafDecide.synth bit G t = Some X ->
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) (denote X).
Proof.
  intro hit. destruct (@DLeafDecide.witness bit G t _ hit) as [T [ok <-]].
  rewrite (@through_term bit t (tag bit) (fun i => eq_refl)). exact (sound ok).
Qed.

Theorem principal G t A :
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) A <->
  exists X, DLeafDecide.synth bit G t = Some X /\
    VIsDefEqU E 0 (telescope bit G) (denote X) A.
Proof.
  split.
  - intro h. rewrite (@through_term bit t (tag bit) (fun i => eq_refl)) in h.
    destruct (@recover G t (ex_intro _ _ h)) as [T ok].
    exists (classify bit T). split;[exact (computes ok)|].
    exact (VIsDefEq_uniqU wf inj (valid G) (sound ok) h).
  - intros (X & yes & eq).
    exact (VDF_defeqDF (VIsDefEqU_of_l wf inj (valid G) eq (proposition w _ X))
      (synthesized yes)).
Qed.

Theorem accepted G t T :
  DLeafDecide.synth bit G t = Some (classify bit T) <->
  VHasType E 0 (telescope bit G) (labelled (tag bit) t) (read_tree (tag bit) T).
Proof.
  rewrite (@through_tree bit T (tag bit) (fun i => eq_refl)). split;[apply synthesized|].
  rewrite principal. intros (X & eq & cast).
  now rewrite (proj1 (free w X (classify bit T) (valid G)) cast) in eq.
Qed.

Theorem inhabits G t :
  DLeafDecide.synth bit G t <> None <->
  VExprWF E 0 (telescope bit G) (labelled (tag bit) t).
Proof.
  split.
  - destruct (DLeafDecide.synth bit G t) as [X|] eqn:out;[|contradiction].
    intros _. exact (ex_intro _ _ (synthesized out)).
  - intros [A ok]. apply principal in ok as (X & eq & _). congruence.
Qed.

Theorem decision G t u :
  DLeafDecide.compare bit G t u = true <->
  VIsDefEqU E 0 (telescope bit G) (labelled (tag bit) t) (labelled (tag bit) u).
Proof.
  unfold DLeafDecide.compare. split.
  - destruct (DLeafDecide.synth bit G t) as [X|] eqn:left;[|discriminate].
    destruct (DLeafDecide.synth bit G u) as [Y|] eqn:right;[|discriminate].
    destruct (eq_formula X Y) as [<-|];[|discriminate].
    intros _. exists (denote X). exact (VDF_proofIrrel
      (proposition w _ X) (synthesized left) (synthesized right)).
  - intros [A eq].
    destruct (proj1 (principal G t A) (VIsDefEq_refl_l eq)) as [X [l _]].
    pose proof (VIsDefEqU_of_l wf inj (valid G) (ex_intro _ _ eq) (synthesized l)) as h.
    destruct (proj1 (principal G u _) (VIsDefEq_refl_r h)) as [Y [r cast]].
    rewrite l,r. destruct (eq_formula X Y) as [|n];[reflexivity|].
    exfalso. apply n. symmetry. exact (proj1 (free w Y X (valid G)) cast).
Qed.

End Programs.
Print Assumptions valid.
Print Assumptions sound.
Print Assumptions recover.
Print Assumptions principal.
Print Assumptions accepted.
Print Assumptions inhabits.
Print Assumptions decision.
