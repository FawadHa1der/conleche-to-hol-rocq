(** The reader, the two typing tests and the public WHNF evaluator
    share the same emitted program. Evaluation is tested at every fuel.
    Typability here is in the indicated declarative environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Reduction WeakHead LabelledProgram BottomWorld
  CallReader ArrowReader ArrowMachine Spectrum.
From Joint Require BottomNormal DLeafDecide Scott.
From Canopy Require Fixed Under Cases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition reads_at F U ps G t T :=
  exists e X,read ps (length G) (emit bottom t)=Some e /\
    read ps (length G) (etch bottom T)=Some X /\ VHasType F U (telescope G) e X.

Definition runs env ps g t := exists f y,whnf f env ps g (emit bottom t)=Accept y.

Section Exact.
Context {F:VEnv} {high:bool} (h:Cases.regime F high) (U:nat).
Let wf:=proj1 h.

Theorem reader ps G t T :
  reads_at F U ps G t T <-> VHasType F U (telescope G) (labelled B t) (A T).
Proof.
  split.
  - intros (e&X&term&hdr&ty). pose proof (BottomNormal.read_scope term) as st.
    rewrite (emit_read (readable ps _) st) in term.
    rewrite (etch_read T (readable ps _)) in hdr.
    injection term as <-. injection hdr as <-. exact ty.
  - intro ty. pose proof (@Fixed.scope F U G t wf (ex_intro _ _ ty)) as st.
    eexists. eexists. exact (conj (emit_read (readable ps _) st) (conj (etch_read T (readable ps _)) ty)).
Qed.

Theorem exact ps G t T : reads_at F U ps G t T <-> Cases.check high G t T=true.
Proof. rewrite reader. symmetry. exact (Cases.checking h U G t T). Qed.

Theorem joint env ps g G t T : slots g (length G) ->
  (reads_at F U ps G t T /\ runs env ps g t <->
    Cases.check high G t T=true /\ wh_halts (forget t)).
Proof.
  intro sg. rewrite <-(exact ps G t T). split;intros [a b];split;try assumption;
    pose proof (proj1 (reader ps G t T) a) as ty;
    pose proof (@Fixed.scope F U G t wf (ex_intro _ _ ty)) as sc.
  - exact (proj1 (halting env sg sc (readable ps _)) b).
  - exact (proj2 (halting env sg sc (readable ps _)) b).
Qed.

Theorem total env ps g G t :
  high=false -> slots g (length G) -> VExprWF F U (telescope G) (labelled B t) ->
  runs env ps g t.
Proof.
  intros low sg ty. pose proof h as other. rewrite low in other.
  pose proof (proj1 (@Under.inhabits F wf (proj2 other) U G t) ty) as yes.
  destruct (DLeafDecide.synth bit G t) as [X|] eqn:s;[|contradiction].
  destruct (@DLeafDecide.witness bit G t X s) as [T [ok _]].
  exact (@BottomNormal.source_halts G t T env ps g sg ok).
Qed.

(** Any scoped divergent program, at any requested tree, is a rank test. *)
Theorem divergence env ps g G t T :
  slots g (length G) -> Arrows.scoped (length G) t ->
  (reads_at F U ps G t T /\ (forall f,whnf f env ps g (emit bottom t)=Decline OutOfFuel)
   <-> at_number F 1 /\ ~wh_halts (forget t)).
Proof.
  intros sg st. rewrite reader,<- (runs_out env sg st (readable ps _)),<- (Cases.selector h).
  split.
  - intros [ty bad]. split;[|assumption]. destruct (Bool.bool_dec high false) as [lo|ne].
    + destruct (@total env ps g G t lo sg (ex_intro _ _ ty)) as (f&y&yes).
      exact (False_rect _ (bad (proj1 (halting env sg st (readable ps _)) (ex_intro _ f (ex_intro _ y yes))))).
    + now destruct high.
  - intros [pos bad]. exact (conj (@Cases.all F high h U G t T pos st) bad).
Qed.

Theorem omega_test env ps a T :
  (reads_at F U ps [] (label (fun _:unit=>a) omega) T /\
    (forall f,whnf f env ps empty_context (emit bottom (label (fun _:unit=>a) omega))=Decline OutOfFuel))
  <-> at_number F 1.
Proof.
  rewrite (@divergence env ps empty_context [] (label (fun _:unit=>a) omega) T) by (intros i lt;inversion lt) || (cbn;lia).
  unfold forget. rewrite roundtrip. exact (conj (fun p=>proj1 p) (fun p=>conj p Scott.omega_never)).
Qed.
End Exact.

Print Assumptions reader.
Print Assumptions exact.
Print Assumptions joint.
Print Assumptions total.
Print Assumptions divergence.
Print Assumptions omega_test.
