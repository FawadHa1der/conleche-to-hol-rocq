(** A block of named metadata identities acts by subtracting its
    length from rounds and comparing depth once with a maximum. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker WhnfPolicy EagerPolicy.
From Front Require Import HeadScan HeadStep.
From Depth Require Import Budget.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition block:=list (name*nat).
Definition names (s:block):=map fst s.
Definition valid env (s:block):=Forall (fun q=>relay env (fst q) (snd q)) s.
Fixpoint need (s:block) :=
  match s with []=>0 | (_,h)::tail=>Nat.max (h+2) (need tail) end.

Lemma bound s f :
  need s<=f <-> forall n h,In (n,h) s -> h+2<=f.
Proof.
  induction s as [|[n h] s ih].
  - cbn. split;[contradiction|lia].
  - cbn [need In]. rewrite Nat.max_lub_iff,ih. split.
    + intros [a b] j k [e|hit];[injection e as <- <-;exact a|exact (b j k hit)].
    + intro all. split;[apply (all n h);now left|intros j k hit;apply (all j k);now right].
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Theorem rounds s n t : valid env s -> named env n ->
  forall m f,run m f (wrap (names s) (call n t))=
   if need s<=?f then run (m-length s) f (call n t) else Decline OutOfFuel.
Proof.
  intros ok found. induction ok as [|[k h] s hit tail ih];intros m f.
  - now rewrite Nat.sub_0_r.
  - cbn [names map fst snd need length] in *.
    assert (next:forall b,exists j x,wrap (map fst s) (call n b)=call j x /\ named env j).
    { intro b. destruct s as [|[j d] s].
      - exists n,b. auto.
      - inversion tail as [|q u head _];subst.
        exists j,(wrap (map fst s) (call n b)). split;[reflexivity|exact (@present env j d head)]. }
    destruct (next t) as (j & x & e & seen).
    unfold names in *. change (wrap ((k)::map fst s) (call n t)) with (call k (wrap (map fst s) (call n t))).
    rewrite e,(@skip mode env ps g m f k h j x hit seen),<-e,ih.
    replace (m-1-length s) with (m-S (length s)) by lia.
    destruct (Nat.leb_spec (h+2) f),(Nat.leb_spec (need s) f),
      (Nat.leb_spec (Nat.max (h+2) (need s)) f);try reflexivity;lia.
Qed.

Theorem method s n t : valid env s -> named env n ->
  forall f,whnf_method (checker_mode mode (S f) env ps) g (wrap (names s) (call n t))=
   if need s<=?f then run (whnf_round_limit mode-length s) f (call n t)
                  else Decline OutOfFuel.
Proof. intros ok hit f. exact (@rounds s n t ok hit _ f). Qed.

Lemma finish m f n t : read env n=Some Terminal -> safe t ->
  run m f (call n t)=if (0<?m) && (1<=?f) then Accept (call n t) else Decline OutOfFuel.
Proof.
  intros get guard. destruct (@held env n get) as (i & ty & hint & hit).
  destruct m as [|m];[reflexivity|].
  change (call n t) with (start false (call n t)) at 1.
  cbn [run_whnf_rounds]. rewrite (@first mode env ps g n i ty hint None hit f false t guard).
  now destruct f.
Qed.

Theorem terminal s n t m f : valid env s -> read env n=Some Terminal -> safe t ->
  run m f (wrap (names s) (call n t))=
   if (length s<?m) && (Nat.max 1 (need s)<=?f)
   then Accept (call n t) else Decline OutOfFuel.
Proof.
  intros ok get guard. destruct (@held env n get) as (i & ty & hint & hit).
  assert (seen:named env n) by now exists i,ty,hint,None.
  rewrite (@rounds s n t ok seen),(@finish _ _ n t get guard).
  destruct (Nat.leb_spec (need s) f),(Nat.ltb_spec 0 (m-length s)),(Nat.leb_spec 1 f),
    (Nat.ltb_spec (length s) m),(Nat.leb_spec (Nat.max 1 (need s)) f);
    try reflexivity;try lia.
Qed.
End Run.

Theorem accepts env ps g s n t fuel :
  valid env s -> read env n=Some Terminal -> safe t -> core_supported env t=true ->
  (whnf fuel env ps g (wrap (names s) (call n t))=Accept (call n t) <->
    length s<normal_whnf_rounds /\ 2<=fuel /\ forall k h,In (k,h) s -> h+3<=fuel).
Proof.
  intros ok get guard sup. destruct fuel as [|f].
  - split;[discriminate|lia].
  - unfold whnf,checker. assert (support:core_supported env (wrap (names s) (call n t))=true).
    { induction (names s);[exact sup|exact IHl]. }
    rewrite support. change (whnf_method (checker_mode NormalReduction (S f) env ps) g (wrap (names s) (call n t))) with (run_whnf_rounds normal_whnf_rounds (step NormalReduction env ps g f)
      (wrap (names s) (call n t))).
    rewrite (@terminal NormalReduction env ps g s n t _ _ ok get guard).
    rewrite <- (Nat.ltb_lt (length s) normal_whnf_rounds).
    destruct (_ && _) eqn:yes.
    + apply andb_true_iff in yes as [lt size]. apply Nat.leb_le in size.
      rewrite Nat.max_lub_iff,bound in size. split;[|reflexivity].
      intros _. split;[exact lt|]. split;[lia|intros k h hit;specialize (proj2 size k h hit);lia].
    + split;[discriminate|]. intros [lt [low all]]. exfalso.
      assert (size:Nat.max 1 (need s)<=f).
      { rewrite Nat.max_lub_iff,bound. split;[lia|intros k h hit;specialize (all k h hit);lia]. }
      now rewrite lt,(proj2 (Nat.leb_le _ _) size) in yes.
Qed.

Print Assumptions bound.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions finish.
Print Assumptions terminal.
Print Assumptions accepts.
