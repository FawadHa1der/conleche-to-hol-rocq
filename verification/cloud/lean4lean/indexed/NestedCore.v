(** The major has its own full loop. The branch consumes two levels
    of recursive depth and continues in the current round. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition timed (d f:nat) (h:expr) :=
  if d <=? f then Accept h else Decline OutOfFuel.

Definition profile ds ps g e h d :=
  forall k, core (S k) ds ps g e = timed d k h.

Section DirectCase.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  (hit:entries ds Direct) {u:level} (ok:check_levels ps [u] = Accept tt).
Variables (M m i t:expr) (xs:list expr).
Let e := core_apps (redex u M m i t) xs.

Lemma dispatch_step k :
  core (S (S k)) ds ps g e =
  (step <- core_reduce_recursor (checker (S k) ds ps) (S k) ds g e ;;
   match step with
   | Some z => core (S k) ds ps g z
   | None => Accept e
   end).
Proof.
  pose proof (@rec_get ds Direct ps u hit ok) as get.
  destruct (app_shape (ExecutableIota.start Direct [u] M m i) t xs) as (f & x & a).
  change (e = EApp f x) in a. rewrite expand_core,a. unfold whnf_core_step.
  rewrite <-a. unfold e. rewrite spine_apps,app_nil_r.
  assert (head : whnf_core_method (checker (S k) ds ps) false g
      (EConst (rec_name owner) [u]) = Accept (EConst (rec_name owner) [u])).
  { change ((ignored <- get_constant ds ps (rec_name owner) [u] ;;
       Accept (EConst (rec_name owner) [u])) =
       Accept (EConst (rec_name owner) [u])). unfold levels in get;cbn [displayed] in get. now rewrite get. }
  assert (quot : core_reduce_quotient (checker (S k) ds ps) ds g e = Accept None).
  { unfold core_reduce_quotient,e. rewrite spine_apps, app_nil_r.
    cbn [redex call ExecutableIota.start argument indexed core_spine]. rewrite (proj1 hit). reflexivity. }
  cbn [redex call ExecutableIota.start argument indexed core_spine]. rewrite head.
  unfold e,core_apps,redex,call in *. cbn [bind ExecutableIota.start argument indexed fold_left] in *.
  now rewrite quot.
Qed.

Lemma low : core 1 ds ps g e = Decline OutOfFuel.
Proof.
  destruct (app_shape (ExecutableIota.start Direct [u] M m i) t xs) as (f & x & a).
  change (e = EApp f x) in a. rewrite a,expand_core. unfold whnf_core_step. destruct (core_spine _ _);reflexivity.
Qed.

Lemma short_major rec k : whnf_method rec g t = Decline OutOfFuel ->
  core_reduce_recursor rec k ds g e = Decline OutOfFuel.
Proof.
  intro no. unfold core_reduce_recursor,e. rewrite spine_apps,app_nil_r.
  cbn [redex call ExecutableIota.start argument indexed core_spine]. rewrite (proj1 hit).
  cbn [recAt decl_kind_of decl_type rec_num_motives rec_num_params rec_num_minors
      rec_num_indices rec_k nindices Nat.add nth_error core_major_induct
      recTy with_index indexed argument B core_spine fst].
  unfold core_to_constructor. now rewrite no.
Qed.

Lemma through P h a b :
  (forall k, whnf_method (checker (S k) ds ps) g t = timed a k (major P)) ->
  profile ds ps g (core_apps (EApp m P) xs) h b ->
  profile ds ps g e h (Nat.max (S a) (S (S b))).
Proof.
  intros maj cont [|k]; [exact low|]. rewrite dispatch_step.
  specialize (maj k). unfold timed in maj |- *.
  destruct (Nat.leb_spec a k).
  - pose proof (@dispatch ds Direct _ (S k) g [u] M m i t xs _ [] [P] hit maj eq_refl) as run.
    change (core_reduce_recursor (checker (S k) ds ps) (S k) ds g e =
      Accept (Some (core_apps (rhs Direct [u]) (M::m::P::xs)))) in run.
    rewrite run. cbn [bind]. destruct k as [|k].
    + destruct (Nat.leb_spec (Nat.max (S a) (S (S b))) 1); [lia|].
      change (core 1 ds ps g (core_apps (EApp (rhs Direct [u]) M) (m::P::xs)) = Decline OutOfFuel).
      destruct (app_shape (rhs Direct [u]) M (m::P::xs)) as [f [x h']].
      rewrite h',expand_core. unfold whnf_core_step. destruct (core_spine _ _);reflexivity.
    + specialize (cont k). unfold timed,core in cont.
      rewrite <- (@branch_round ds Direct ps k false g [u] M m P xs) in cont.
      cbn [Nat.add] in cont. unfold core. rewrite cont. destruct (Nat.leb_spec b k), (Nat.leb_spec (Nat.max (S a) (S (S b))) (S (S k)));try lia;reflexivity.
  - rewrite (short_major _ maj). destruct (Nat.leb_spec (Nat.max (S a) (S (S b))) (S k));try lia;reflexivity.
Qed.
End DirectCase.

Print Assumptions dispatch_step.
Print Assumptions low.
Print Assumptions short_major.
Print Assumptions through.
