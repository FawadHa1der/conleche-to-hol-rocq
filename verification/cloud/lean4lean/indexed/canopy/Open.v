(** Relative version of Joint.BottomProgram. The extra context K may
    contain arbitrary dependent declarations. Bound variables in a
    program must refer to the translated prefix G or to local binders. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import BottomWorld.

Section Programs.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable U:nat.
Variable K:list VExpr.
Hypothesis ctxK:VCtxWF E U K.

Lemma valid G : VCtxWF E U (telescope G++K).
Proof.
  induction G as [|a G ih];[exact ctxK|].
  exact (vctx_cons ih (formed wf U _ a)).
Qed.

Lemma at_slot G i a : nth_error G i=Some a -> VLookup (telescope G++K) i (A a).
Proof.
  revert i. induction G as [|x G ih];intros [|i] h;try discriminate.
  - injection h as ->. pose proof (VLookupZero (A a) (telescope G++K)) as z.
    unfold vlift in z. rewrite stationary in z. exact z.
  - pose proof (VLookupSucc (A x) (ih i h)) as z.
    unfold vlift in z. rewrite stationary in z. exact z.
Qed.

Theorem sound G t T : typed (DLeafSimple.compatible bit) G t T ->
  VHasType E U (telescope G++K) (labelled B t) (A T).
Proof.
  intro source. induction source as [G i T H|G a b x ok IHsource|
    G a f x b fn IHsource1 arg IHsource2|G t a b ok IHsource H].
  - exact (@VDF_bvar E U _ _ _ (@at_slot G i T H)).
  - rewrite fork. exact (VHasType_lam (formed wf U _ a) IHsource).
  - rewrite fork in IHsource1.
    pose proof (VHasType_app IHsource1 IHsource2) as h. rewrite fixed in h. exact h.
  - rewrite (proj1 (same _ _) H) in IHsource. exact IHsource.
Qed.

(** The failure mode is specific to the syntax of programs. An
    arbitrary proposition *can* be fed to a proof of bottom. *)
Lemma no_sort_type G x X u :
  VHasType E U (telescope G++K) x (A X) ->
  ~ VHasType E U (telescope G++K) x (VSort u).
Proof.
  intros h bad. exact (@not_sort E inj U _ X u (valid G)
    (VIsDefEq_uniqU wf inj (valid G) bad h)).
Qed.

Theorem recover G t (st:Arrows.scoped (length G) t) : VExprWF E U (telescope G++K) (labelled B t) ->
  exists T, typed (DLeafSimple.compatible bit) G t T.
Proof.
  revert G st. induction t as [i|a b ih|f jf x jx];intros G st [T ty].
  - assert (ok:nth_error G i<>None) by (apply nth_error_Some;exact st).
    destruct (nth_error G i) as [u|] eqn:hit;[|contradiction].
    exists u. exact (Arrows.lookup _ _ _ _ hit).
  - destruct (VHasType_lam_inv wf (valid G) ty) as [_ [Y body]].
    destruct (ih (a::G) st (ex_intro _ Y body)) as [R ok]. exists (arr a R). now apply introT.
  - pose proof (valid G) as ctx.
    destruct (VHasType_app_inv wf ctx ty) as [D [R [fn arg]]].
    destruct (jf G (proj1 st) (ex_intro _ _ fn)) as [F op],(jx G (proj2 st) (ex_intro _ _ arg)) as [X operand].
    pose proof (VIsDefEq_uniqU wf inj ctx (sound op) fn) as pi.
    destruct F as [i|l r].
    + change (VIsDefEqU E U (telescope G++K) (VForallE (VSort VLZero) (VBVar 0))
        (VForallE D R)) in pi.
      destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx pi)) as [u dom].
      exfalso. exact (no_sort_type (sound operand) (VDF_defeqDF (VDF_symm dom) arg)).
    + rewrite fork in pi.
      destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx pi)) as [u dom].
      pose proof (VDF_defeqDF (VDF_symm dom) arg) as right.
      exists r. eapply elimT;[exact op|]. eapply changeT;[exact operand|].
      exact (proj1 (@rigid E wf inj U _ X l ctx)
        (VIsDefEq_uniqU wf inj ctx (sound operand) right)).
Qed.

Theorem exact_type G t T (st:Arrows.scoped (length G) t) :
  VHasType E U (telescope G++K) (labelled B t) (A T) <->
  typed (DLeafSimple.compatible bit) G t T.
Proof.
  split;[|apply sound].
  intro ty. destruct (@recover G t st (ex_intro _ _ ty)) as [R h].
  eapply changeT;[exact h|].
  exact (proj1 (@rigid E wf inj U _ R T (valid G))
    (VIsDefEq_uniqU wf inj (valid G) (sound h) ty)).
Qed.

Theorem accepted G t T (st:Arrows.scoped (length G) t) :
  DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit T) <->
  VHasType E U (telescope G++K) (labelled B t) (A T).
Proof.
  rewrite (@exact_type G t T st). split;[|apply DLeafDecide.computes].
  intro ok. destruct (@DLeafDecide.witness bit G t _ ok) as [X [h eq]].
  eapply changeT;[exact h|exact eq].
Qed.

Theorem principal G t Y (st:Arrows.scoped (length G) t) :
  VHasType E U (telescope G++K) (labelled B t) Y <->
  exists T, DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit T) /\
    VIsDefEqU E U (telescope G++K) (A T) Y.
Proof.
  split.
  - intro h. destruct (@recover G t st (ex_intro _ _ h)) as [T ok].
    exists T. split;[exact (DLeafDecide.computes ok)|].
    exact (VIsDefEq_uniqU wf inj (valid G) (sound ok) h).
  - intros [T [yes eq]].
    exact (VDF_defeqDF (VIsDefEqU_of_l wf inj (valid G) eq (formed wf U _ T))
      (proj1 (@accepted G t T st) yes)).
Qed.

Theorem inhabits G t (st:Arrows.scoped (length G) t) :
  DLeafDecide.synth bit G t<>None <->
  VExprWF E U (telescope G++K) (labelled B t).
Proof.
  split.
  - destruct (DLeafDecide.synth bit G t) as [X|] eqn:out;[|contradiction].
    intros _. destruct (@DLeafDecide.witness bit G t X out) as [T [ok _]].
    exact (ex_intro _ _ (sound ok)).
  - intros [Y h]. apply (@principal G t Y st) in h as (T & eq & _). congruence.
Qed.

Theorem decision G t u (st:Arrows.scoped (length G) t) (su:Arrows.scoped (length G) u) :
  DLeafDecide.compare bit G t u=true <->
  VIsDefEqU E U (telescope G++K) (labelled B t) (labelled B u).
Proof.
  unfold DLeafDecide.compare. split.
  - destruct (DLeafDecide.synth bit G t) as [X|] eqn:l;[|discriminate].
    destruct (DLeafDecide.synth bit G u) as [Y|] eqn:r;[|discriminate].
    destruct (DLeafDecide.eq_formula X Y) as [<-|];[|discriminate].
    intros _. destruct (@DLeafDecide.witness bit G t _ l) as [T [_ <-]].
    exists (A T). exact (VDF_proofIrrel (formed wf U _ T)
      (proj1 (@accepted G t T st) l) (proj1 (@accepted G u T su) r)).
  - intros [Y eq].
    destruct (proj1 (@principal G t Y st) (VIsDefEq_refl_l eq)) as [T [l _]].
    pose proof (VIsDefEqU_of_l wf inj (valid G) (ex_intro _ _ eq)
      (proj1 (@accepted G t T st) l)) as h.
    rewrite l,(proj2 (@accepted G u T su) (VIsDefEq_refl_r h)).
    destruct (DLeafDecide.eq_formula _ _);congruence.
Qed.
End Programs.

Print Assumptions valid.
Print Assumptions at_slot.
Print Assumptions sound.
Print Assumptions no_sort_type.
Print Assumptions recover.
Print Assumptions exact_type.
Print Assumptions accepted.
Print Assumptions principal.
Print Assumptions inhabits.
Print Assumptions decision.
