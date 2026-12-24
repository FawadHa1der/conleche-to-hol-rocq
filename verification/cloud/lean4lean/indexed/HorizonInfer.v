(** Transport open inference and checking by following only those
    operator types and arguments reached by the source analysis. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.
From Joint Require HorizonReverse.
From Joint Require HorizonCompare.

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Variable bit : nat -> bool.

Lemma type_step a n g mode :
  infer_step (checker n e []) n e [] mode g (paint bit a) =
  infer_step (checker n ds []) n ds [] mode g (paint bit a).
Proof.
  destruct n.
  - rewrite !HorizonBase.starved by (exact live || apply HorizonBase.base). reflexivity.
  - rewrite !HorizonBase.sorted by (exact live || apply HorizonBase.base). reflexivity.
Qed.

Definition run G t n := infer_step (checker n e []) n e [] true (context_of bit G) (body bit t).

Lemma baseline G t n : AtomInfer.step n (context_of bit G) (body bit t) =
  answer bit n (analyze bit G t).
Proof. exact (@AtomInfer.cost bit n G (label_type bit) t (fun _ => eq_refl)). Qed.

Lemma arguments g t a n T :
  (ok <- application_type_defeq (checker n e []) g (body bit t) (paint bit a) (paint bit T) ;;
   require ok TypeMismatch) =
  (ok <- application_type_defeq (checker n ds []) g (body bit t) (paint bit a) (paint bit T) ;;
   require ok TypeMismatch).
Proof.
  unfold body,application_type_defeq. rewrite !AtomView.eager.
  pose proof (@HorizonCompare.same e live bit a T n g) as eq.
  unfold HorizonTag.conv,MotiveUnder.conv in eq. now rewrite eq.
Qed.

Lemma head env (v:find_decl LimitDecl.nameB env=Some LimitGate.indB) g n c :
  whnf_method (checker n env []) g (tag_type c)=
  if 2 <=? n then Accept (tag_type c) else Decline OutOfFuel.
Proof.
  destruct n as [|[|n]];[reflexivity|reflexivity|exact (@HorizonBase.tag_head env v c n g)].
Qed.

Lemma step G t n :
  run G t n = AtomInfer.step n (context_of bit G) (body bit t).
Proof.
  revert G. induction t as [i|a t ih|t it u iu];intro G.
  - reflexivity.
  - specialize (ih (a::G)). unfold run,AtomInfer.step in *. rewrite AtomProof.lambda.
    cbn [context_of] in ih. cbn [infer_step]. rewrite type_step,ih.
    destruct n;[reflexivity|]. rewrite HorizonBase.sorted by apply HorizonBase.base.
    cbn [Syntax.bind]. now rewrite !CrossBase.whnf_sort by apply ShapeFrontSort.checked.
  - specialize (it G). specialize (iu G).
    unfold run in *. change (body bit (app t u)) with (EApp (body bit t) (body bit u)).
    unfold AtomInfer.step in *. cbn [infer_step].
    rewrite it,iu. fold (AtomInfer.step n (context_of bit G)).
    rewrite !baseline. unfold answer.
    destruct (analyze bit G t) as [k [[i|a b]|err]];cbn [fst snd];destruct (k <=? n);[|reflexivity| |reflexivity|reflexivity|reflexivity].
    + cbn [outcome Syntax.bind paint].
      rewrite !head by (exact live || apply HorizonBase.base).
      destruct (2 <=? n);reflexivity.
    + destruct n;[reflexivity|]. cbn [outcome Syntax.bind paint].
      rewrite !CrossBase.whnf_pi. cbn [Syntax.bind].
      generalize (S n). intro j.
      destruct (analyze bit G u) as [m [T|err]];cbn [fst snd];destruct (m <=? j);[|reflexivity|reflexivity|reflexivity].
      cbn [outcome Syntax.bind]. now rewrite arguments.
Qed.

Theorem public G t f :
  infer f e [] (context_of bit G) (body bit t) =
  infer f ds [] (context_of bit G) (body bit t).
Proof. destruct f;[reflexivity|apply step]. Qed.

Lemma sort g a f :
  sort_of (checker f e []) g (paint bit a) = sort_of (checker f ds []) g (paint bit a).
Proof.
  rewrite AtomCheck.sort. unfold sort_of.
  change (infer_method (checker f ?env []) g (paint bit a)) with (infer f env [] g (paint bit a)).
  rewrite HorizonBase.header by exact live.
  destruct f as [|[|n]];[reflexivity|reflexivity|]. cbn [Nat.leb Syntax.bind].
  now rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked.
Qed.

Theorem checking G t a f :
  check f e [] (context_of bit G) (body bit t) (paint bit a) =
  check f ds [] (context_of bit G) (body bit t) (paint bit a).
Proof.
  unfold check. rewrite sort,public. unfold body. rewrite AtomInfer.public.
  destruct (sort_of _ _ _) as [v| |];try reflexivity.
  destruct (analyze bit G t) as [m [x|err]];cbn [fst snd];destruct (S m <=? f);try reflexivity.
  cbn [Syntax.bind outcome]. now rewrite HorizonCompare.conversion by exact live.
Qed.
End Transport.

Print Assumptions type_step.
Print Assumptions arguments.
Print Assumptions head.
Print Assumptions step.
Print Assumptions public.
Print Assumptions sort.
Print Assumptions checking.
