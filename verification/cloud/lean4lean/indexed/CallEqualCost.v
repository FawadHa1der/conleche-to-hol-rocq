(** Exact left-to-right cost, including short-circuiting on an
    invalid first term and skipping raw conversion on type mismatch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require Import PrefixMatchAlias.
From Joint Require ReferenceInfer ReferencePublic BottomRaw BottomRawInfer BottomCompare
  CrossBase ShapeBase AtomView BottomSelfRaw BottomCheck BottomInfer AtomCost BottomCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import AtomCost BottomCost.
From Joint Require CallEqualRaw AtomProof.
From Joint Require Import ReferencePublic.

Definition observed env g t (x:sample) :=
  (forall f, infer f env [] g t=
    if S (fst x)<=?f then outcome (snd x) else Decline OutOfFuel) /\
  (forall b, snd x=returns b -> CallEqualRaw.known env g t b).

Definition assess t u (x y:sample) : nat * result unit :=
  let first := S (fst x) in
  let both := Nat.max first (S (fst y)) in
  match snd x,snd y with
  | fails e,_ => (first,Reject e)
  | returns _,fails e => (both,Reject e)
  | returns a,returns b =>
    let types := Nat.max both (BottomCompare.bill a b) in
    if BottomCompare.same a b then
      (Nat.max types (CallEqualRaw.fee t u a b),Accept tt)
    else (types,Reject TypeMismatch)
  end.

Definition response (y:nat*result unit) f :=
  if fst y<=?f then snd y else Decline OutOfFuel.

Lemma local env G t : observed env (ctx G) (body t) (analyze G t).
Proof.
  split;[apply BottomInfer.public|].
  intros b eq. apply CallEqualRaw.local,AtomProof.of_synth.
  rewrite <-BottomCost.source. unfold meaning. now rewrite eq.
Qed.

Lemma call_type a b G t c : snd (sample_at a b G t)=returns c -> b=c.
Proof.
  unfold sample_at,supplied. destruct (analyze G t) as [k [d|e]];cbn [snd];[|discriminate].
  destruct (BottomCompare.same a d);congruence.
Qed.

Lemma named env n s a b value G t :
  find_decl n env=Some (entry s n [] (paint (arr a b)) value) ->
  observed env (ctx G) (call n t) (sample_at a b G t).
Proof.
  intro hit. split;[exact (@infer_result env n s a b value hit G t)|].
  intros c eq. rewrite <-(@call_type a b G t c eq).
  exact (@CallEqualRaw.named env n s a b value hit G t).
Qed.

Theorem public env g t u x y f : observed env g t x -> observed env g u y ->
  (forall rec n, core_alpha_eq t u=false -> core_quick rec n g t u=Accept None) ->
  check_defeq f env [] g t u=response (assess t u x y) f.
Proof.
  intros [first lt] [second rt] quick.
  unfold check_defeq,response,assess. rewrite first,second.
  destruct x as [m [a|e]],y as [n [b|d]];cbn [fst snd] in *;
    try rewrite !BottomRaw.budget;
    destruct (S m<=?f) eqn:l,(S n<=?f) eqn:r;try reflexivity;
    destruct (BottomCompare.same a b) eqn:out;
    cbn [fst snd];rewrite !BottomRaw.budget,l,r;try reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b<=?f);[|reflexivity].
    cbn [Syntax.bind require].
    rewrite (@CallEqualRaw.raw env g f t u a b (lt a eq_refl) (rt b eq_refl) quick).
    unfold CallEqualRaw.answer. rewrite out,orb_true_r.
    destruct (CallEqualRaw.fee t u a b<=?f);reflexivity.
  - cbn [outcome Syntax.bind]. rewrite BottomCheck.conversion,out.
    destruct (BottomCompare.bill a b<=?f);reflexivity.
Qed.

Lemma final t u x y :
  snd (assess t u x y)=Accept tt \/ exists e, snd (assess t u x y)=Reject e.
Proof.
  unfold assess. destruct x as [m [a|e]],y as [n [b|d]];
    cbn [fst snd];try (right;eexists;reflexivity).
  destruct (BottomCompare.same a b);[left;reflexivity|right;eexists;reflexivity].
Qed.

Theorem timeout t u x y f :
  response (assess t u x y) f=Decline OutOfFuel <-> f<fst (assess t u x y).
Proof.
  unfold response. destruct (Nat.leb_spec (fst (assess t u x y)) f).
  - destruct (final t u x y) as [yes|[e no]];[rewrite yes|rewrite no];split;intro;try discriminate;lia.
  - intuition.
Qed.

Definition match_types (x y:sample) :=
  exists a b, snd x=returns a /\ snd y=returns b /\ BottomCompare.same a b=true.

Lemma success t u x y : snd (assess t u x y)=Accept tt <-> match_types x y.
Proof.
  unfold assess,match_types. destruct x as [m [a|e]],y as [n [b|d]];cbn [fst snd].
  1: destruct (BottomCompare.same a b) eqn:ok.
  1: split;[intro;exists a,b;auto|reflexivity].
  1: { split;[discriminate|]. intros [a' [b' [p [q r]]]]. congruence. }
  all: split;[discriminate|intros [a' [b' [p [q _]]]];congruence].
Qed.

Theorem accepted t u x y f :
  response (assess t u x y) f=Accept tt <->
  fst (assess t u x y)<=f /\ match_types x y.
Proof.
  unfold response. rewrite <-(success t u x y).
  destruct (Nat.leb_spec (fst (assess t u x y)) f);[tauto|split;[discriminate|intros [bad _];lia]].
Qed.

Print Assumptions local.
Print Assumptions call_type.
Print Assumptions named.
Print Assumptions public.
Print Assumptions final.
Print Assumptions timeout.
Print Assumptions success.
Print Assumptions accepted.
