(** Declarative typability entails weak-head termination in any
    executable environment. A returned term has the same synthesis
    and preserves every semantic result type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld BottomProgram.

Lemma read_scope ps t k p e : read ps k (emit p t)=Some e -> Arrows.scoped k t.
Proof.
  revert k p e. induction t as [i|a b ih|f jf x jx];intros k p e;
    cbn [emit read Arrows.scoped].
  - destruct (Nat.ltb_spec i k);[auto|discriminate].
  - destruct (read ps k (etch p a));[|discriminate].
    destruct (read ps (S k) (emit (raise p) b)) eqn:ok;[|discriminate].
    intros _. eapply ih. exact ok.
  - destruct (read ps k (emit p f)) eqn:fn;[|discriminate].
    destruct (read ps k (emit p x)) eqn:arg;[|discriminate].
    intros _. split;[eapply jf;exact fn|eapply jx;exact arg].
Qed.

Lemma source_halts G t T env ps g : slots g (length G) ->
  typed (DLeafSimple.compatible bit) G t T ->
  exists f y, whnf f env ps g (emit bottom t)=Accept y.
Proof.
  intros sg source.
  exact (proj2 (halting env sg (DLeafMachine.scope source) (readable ps _))
    (DLeafRealize.normal source)).
Qed.

Section Programs.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable U:nat.

Theorem reflects G t T ps :
  (exists e X, read ps (length G) (emit bottom t)=Some e /\
    read ps (length G) (etch bottom T)=Some X /\ VHasType E U (telescope G) e X) <->
  DLeafDecide.synth bit G t=Some (DLeafSimple.classify bit T).
Proof.
  rewrite (accepted wf inj U). split.
  - intros (e & X & term & hdr & h).
    pose proof (read_scope term) as sc.
    rewrite (emit_read (readable ps _) sc) in term.
    rewrite (etch_read T (readable ps _)) in hdr.
    injection term as <-. injection hdr as <-. exact h.
  - intro h. pose proof (proj1 (exact_type wf inj U G t T) h) as source.
    eexists. eexists. exact (conj (emit_read (readable ps _) (DLeafMachine.scope source))
      (conj (etch_read T (readable ps _)) h)).
Qed.

Theorem halts G t env ps g : slots g (length G) ->
  VExprWF E U (telescope G) (labelled B t) ->
  exists f y, whnf f env ps g (emit bottom t)=Accept y.
Proof.
  intros sg h. destruct (@recover E wf inj U G t h) as [T source].
  exact (source_halts env ps sg source).
Qed.

Theorem no_type_for_divergence G t env ps g :
  slots g (length G) ->
  (forall f, whnf f env ps g (emit bottom t)=Decline OutOfFuel) ->
  ~VExprWF E U (telescope G) (labelled B t).
Proof.
  intros sg diverges typ. destruct (@halts G t env ps g sg typ) as (f & y & ok).
  rewrite diverges in ok. discriminate.
Qed.

Theorem preserves G t env ps g f y :
  slots g (length G) ->
  VExprWF E U (telescope G) (labelled B t) ->
  whnf f env ps g (emit bottom t)=Accept y ->
  exists u, y=emit bottom u /\ read ps (length G) y=Some (labelled B u) /\
    DLeafDecide.synth bit G t = DLeafDecide.synth bit G u /\
    (forall Y, VHasType E U (telescope G) (labelled B t) Y ->
      VIsDefEq E U (telescope G) (labelled B t) (labelled B u) Y) /\
    (forall pat, VWHRedS E U pat (telescope G) (labelled B t) (labelled B u) /\
      VWHNF E U pat (telescope G) (labelled B u)).
Proof.
  intros sg typ ok.
  destruct (@recover E wf inj U G t typ) as [T source].
  pose proof (DLeafMachine.scope source) as sc.
  destruct (proj1 (result_image env y sg sc (readable ps _)) (ex_intro _ _ ok))
    as (u & path & -> & done).
  assert (run : forall pat, VWHRedS E U pat (telescope G) (labelled B t) (labelled B u)).
  { intro pat. rewrite labelled_wh_image. now exists u. }
  pose proof (fun Y => @SafeBeta.safe_wh_star E wf inj U _ _ _ Y (valid wf U G) (run vpat_empty)) as safe.
  pose proof (VIsDefEq_refl_r (safe _ (sound wf U source))) as result.
  exists u. split;[reflexivity|].
  split;[exact (emit_read (readable ps _) (label_scope_steps sc path))|].
  split.
  - now rewrite (DLeafDecide.computes source),(proj2 (accepted wf inj U G u T) result).
  - split;[exact safe|]. intro pat. split;[apply run|now apply labelled_whnf].
Qed.
End Programs.

Print Assumptions read_scope.
Print Assumptions source_halts.
Print Assumptions reflects.
Print Assumptions halts.
Print Assumptions no_type_for_divergence.
Print Assumptions preserves.
