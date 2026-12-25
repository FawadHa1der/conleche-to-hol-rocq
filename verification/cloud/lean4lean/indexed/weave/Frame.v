(** A first-order application frame. Every operand is closed, so
    substitution only needs to change the operator. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView.
From Joint Require AtomProof DLeafSimple DLeafMachine DLeafDecide PolicyLocal Scott.
From Beta Require Batch.
From Least Require Domain DomainRun Install.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint feed (t:tm tree) (xs:list (tm tree)) :=
  match xs with []=>t | x::ys=>feed (app t x) ys end.
Definition frame xs:=feed (var 0) xs.
Definition closed (xs:list (tm tree)):=Forall (Arrows.scoped 0) xs.
Local Abbreviation derives:=(Arrows.typed (DLeafSimple.compatible bit)).

Lemma untouched t p d : Arrows.scoped d t -> Arrows.sub d p t=t :> tm tree.
Proof.
  induction t as [i|a v ih|f l x r] in d,p|-*;cbn [Arrows.scoped Arrows.sub].
  - intro lt. rewrite (proj2 (Nat.eqb_neq i d) ltac:(lia)),(proj2 (Nat.ltb_ge d i) ltac:(lia)). reflexivity.
  - intro sc. now rewrite ih.
  - intros [sc ok]. now rewrite l,r.
Qed.

Lemma plug t xs p : closed xs -> Arrows.sub 0 p (feed t xs)=feed (Arrows.sub 0 p t) xs.
Proof.
  intro all. induction all as [|x xs sc _ ih] in t|-*;[reflexivity|].
  cbn [feed]. rewrite ih. cbn [Arrows.sub]. now rewrite (@untouched x p 0 sc).
Qed.

Lemma scope_more t n d : n<=d -> Arrows.scoped n t -> Arrows.scoped d (t:tm tree).
Proof.
  induction t in d,n|-*;cbn [Arrows.scoped];intros le sc.
  - lia.
  - eapply IHt;[|eassumption]. lia.
  - destruct sc as [l r]. exact (conj (IHt1 n d le l) (IHt2 n d le r)).
Qed.

Lemma scope d t xs : Arrows.scoped d t -> closed xs -> Arrows.scoped d (feed t xs).
Proof.
  intros sc all. induction all as [|x xs sx _ ih] in t,sc|-*;[assumption|].
  apply ih. exact (conj sc (@scope_more x 0 d (Nat.le_0_l _) sx)).
Qed.

Lemma scoped xs : closed xs -> Arrows.scoped 1 (frame xs).
Proof. exact (@scope 1 (var 0) xs (Nat.lt_0_succ _)). Qed.

Lemma emit t xs : body (feed t xs)=core_apps (body t) (map body xs).
Proof. induction xs as [|x xs ih] in t|-*;[reflexivity|exact (ih (app t x))]. Qed.

Theorem beta b xs x : closed xs ->
  core_beta (Domain.value b (frame xs)) [x]=core_apps x (map body xs).
Proof.
  intro all.
  assert (eq:core_beta (Domain.value b (frame xs)) [x]=instantiate_many (body (frame xs)) [x])
    by (destruct (frame xs);reflexivity).
  rewrite eq,instantiate_many_single. unfold instantiate,frame. rewrite emit,Batch.apps.
  assert (same:map (Syntax.subst 0 x) (map body xs)=map body xs).
  { clear eq. induction all as [|y ys sy _ ih];[reflexivity|].
    cbn [map]. now rewrite (@PolicyLocal.closed y 0 x sy),ih. }
  now rewrite same.
Qed.

Theorem applied a t p xs :
  core_apps (Domain.value a t) (body p::map body xs)=body (feed (DomainRun.applied a t p) xs).
Proof.
  rewrite emit. change (body (DomainRun.applied a t p)) with
    (EApp (body (lam a t)) (body p)). now rewrite BottomView.lambda.
Qed.

Lemma context G H t : Arrows.scoped 0 t ->
  DLeafDecide.synth bit G t=DLeafDecide.synth bit H t.
Proof.
  intro sc. exact (eq_trans (@Install.context [] t G sc) (eq_sym (@Install.context [] t H sc))).
Qed.

Lemma transport G H t u xs :
  DLeafDecide.synth bit G t=DLeafDecide.synth bit H u ->
  closed xs -> DLeafDecide.synth bit G (feed t xs)=DLeafDecide.synth bit H (feed u xs).
Proof.
  intros eq all. induction all as [|x xs sx _ ih] in t,u,eq|-*;[assumption|].
  apply ih. cbn [DLeafDecide.synth]. now rewrite eq,(@context G H x sx).
Qed.

Theorem replace G b d t xs : derives G t b -> closed xs ->
  (derives G (feed t xs) d <-> derives [b] (frame xs) d).
Proof.
  intros ty all. pose proof (@transport G [b] t (var 0) xs (DLeafDecide.computes ty) all) as eq.
  unfold frame. split;intro h;apply AtomProof.of_synth.
  - rewrite <-eq. now apply DLeafDecide.computes.
  - rewrite eq. now apply DLeafDecide.computes.
Qed.

Theorem typed a b d t xs : derives [a] t b -> derives [b] (frame xs) d -> closed xs ->
  derives [a] (feed t xs) d.
Proof. intros ty out all. exact (proj2 (@replace _ _ d _ xs ty all) out). Qed.

Theorem checked G a b d t p xs :
  derives [a] t b -> derives [b] (frame xs) d -> derives G p a -> closed xs ->
  derives G (feed (DomainRun.applied a t p) xs) d.
Proof.
  intros fn outer arg all.
  refine (proj2 (@replace G b d (DomainRun.applied a t p) xs _ all) outer).
  apply (@elimT _ _ a);[|assumption]. apply introT,AtomProof.of_synth.
  change (DLeafDecide.synth bit ([a]++G) t=Some (DLeafSimple.classify bit b)).
  rewrite Install.context by exact (DLeafMachine.scope fn). now apply DLeafDecide.computes.
Qed.

Lemma step t u xs : wh_step (forget t) (forget u) ->
  wh_step (forget (feed t xs)) (forget (feed u xs)).
Proof. induction xs as [|x xs ih] in t,u|-*;intro p;[assumption|]. apply ih. now apply wh_app. Qed.

Theorem halts a t p xs env ps g : Arrows.scoped 1 t -> Arrows.scoped 0 p -> closed xs ->
  ((exists f y,whnf f env ps g (body (feed (DomainRun.applied a t p) xs))=Accept y) <->
    wh_halts (Arrows.sub 0 (forget p) (forget (feed t xs)))).
Proof.
  intros st sp all. assert (sg:slots g 0) by (intros i lt;lia).
  pose proof (@scope 0 (DomainRun.applied a t p) xs (conj st sp) all) as sc.
  rewrite (@halting env ps g 0 bottom B _ sg sc (readable ps _)).
  apply Scott.wh_iff. unfold forget. rewrite <-sub_map,plug by assumption.
  apply step. unfold forget. rewrite sub_map. constructor.
Qed.

Print Assumptions untouched.
Print Assumptions plug.
Print Assumptions scope_more.
Print Assumptions scope.
Print Assumptions scoped.
Print Assumptions emit.
Print Assumptions beta.
Print Assumptions applied.
Print Assumptions context.
Print Assumptions transport.
Print Assumptions replace.
Print Assumptions typed.
Print Assumptions checked.
Print Assumptions step.
Print Assumptions halts.
