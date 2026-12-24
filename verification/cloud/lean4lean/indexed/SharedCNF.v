(** Encode a Boolean formula in conjunctive normal form by the two
    shared levels of ONE recursor. The input has no successors.
    The output has a constant floor of one. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import LimitDecl SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition literal := (nat * bool)%type.
Definition clause := list literal.
Definition formula := list clause.
Definition holds (p:nat -> bool) (f:formula) :=
  forall c, In c f -> exists l, In l c /\ p (fst l) = snd l.
Definition satisfiable (f:formula) := exists p, holds p f.
Definition scoped d (f:formula) :=
  forall c, In c f -> forall l, In l c -> fst l < d.

(** Parameter 0 carries the signal. A pair of slots for each variable
    records which polarity is enabled. The input sees all slot values
    and also the signal whenever both polarities are enabled. *)
Definition pos i := VLParam (S (i+i)).
Definition neg i := VLParam (S (S (i+i))).
Definition wire (l:literal) := if snd l then pos (fst l) else neg (fst l).
Definition penalty i :=
  VLMax (VLMax (pos i) (neg i)) (VLIMax (VLIMax a (pos i)) (neg i)).
Fixpoint input d :=
  match d with 0 => VLZero | S k => VLMax (input k) (penalty k) end.
Fixpoint disj (c:clause) :=
  match c with [] => VLZero | l::ls => VLMax (wire l) (disj ls) end.
Fixpoint gates (f:formula) :=
  match f with [] => a | c::cs => VLIMax (gates cs) (disj c) end.
Definition output f := VLMax (VLSucc VLZero) (gates f).
Definition arity d := S (d+d).

Lemma input_wf d : vlevel_wf (arity d) (input d).
Proof.
  induction d as [|d ih]; [exact I|]. split.
  - eapply vlevel_wf_mono; [|exact ih]. unfold arity. lia.
  - unfold arity,penalty,pos,neg,a. cbn [vlevel_wf]. repeat split; lia.
Qed.

Lemma output_wf d f : scoped d f -> vlevel_wf (arity d) (output f).
Proof.
  intro sc. split; [exact I|].
  induction f as [|c cs ih]; [exact (Nat.lt_0_succ _)|]. split.
  - apply ih. intros k m. apply sc. now right.
  - specialize (sc c (or_introl eq_refl)). clear ih.
    induction c as [|[i b] ls ih]; [exact I|]. split.
    + pose proof (sc _ (or_introl eq_refl)) as hi.
      destruct b; cbn [wire snd fst vlevel_wf pos neg] in *; unfold arity; lia.
    + apply ih. intros l m. apply sc. now right.
Qed.

Lemma gates_depth f : depth (gates f) = 0.
Proof.
  induction f as [|c cs ih]; [reflexivity|]. cbn [gates depth]. rewrite ih,Nat.max_0_l.
  clear ih. induction c as [|[i b] ls ih]; [reflexivity|].
  cbn [disj depth]. rewrite ih. now destruct b.
Qed.

Lemma output_depth f : depth (output f) = 1.
Proof. unfold output. cbn [depth]. now rewrite gates_depth. Qed.

Lemma on c xs : 0 < vlevel_eval xs (disj c) <->
  exists l, In l c /\ 0 < vlevel_eval xs (wire l).
Proof.
  induction c as [|l ls ih].
  - split; [cbn;lia|intros [u [[] _]]].
  - cbn [disj vlevel_eval]. split.
    + intro h. destruct (lt_dec 0 (vlevel_eval xs (wire l))).
      * exists l. split; [now left|assumption].
      * destruct (proj1 ih ltac:(lia)) as [u [m p]]. exists u. split; [now right|exact p].
    + intros [u [[<-|m] p]]; [lia|].
      pose proof (proj2 ih (ex_intro _ u (conj m p))). lia.
Qed.

Lemma penalty_le d i xs : i < d ->
  vlevel_eval xs (penalty i) <= vlevel_eval xs (input d).
Proof.
  induction d as [|d ih]; [lia|]. cbn [input vlevel_eval].
  intro h. destruct (Nat.eq_dec i d); [subst;lia|specialize (ih ltac:(lia));lia].
Qed.

Lemma slots d i xs : i < d ->
  let p := vlevel_eval xs (pos i) in let n := vlevel_eval xs (neg i) in
  let k := vlevel_eval xs (input d) in
  p <= k /\ n <= k /\ (0 < p -> 0 < n -> vlevel_eval xs a <= k).
Proof.
  intro h. pose proof (penalty_le xs h) as t.
  unfold penalty in t. cbn [vlevel_eval] in t. cbv zeta.
  unfold vlevel_imax_nat in t.
  destruct (vlevel_eval xs (pos i)), (vlevel_eval xs (neg i)); lia.
Qed.

Lemma disj_le d c xs : (forall l, In l c -> fst l < d) ->
  vlevel_eval xs (disj c) <= vlevel_eval xs (input d).
Proof.
  induction c as [|[i b] ls ih]; intros sc; [cbn;lia|].
  specialize (ih (fun l m => sc _ (or_intror m))).
  pose proof (@slots d i xs (sc _ (or_introl eq_refl))) as h. cbv zeta in h.
  destruct b; cbn [disj vlevel_eval wire fst snd]; lia.
Qed.

Lemma gates_high d f xs : scoped d f ->
  vlevel_eval xs (input d) < vlevel_eval xs (gates f) ->
  vlevel_eval xs (input d) < vlevel_eval xs a /\
    forall c, In c f -> 0 < vlevel_eval xs (disj c).
Proof.
  induction f as [|c cs ih]; intros sc h.
  - split; [exact h|intros z []].
  - cbn [gates vlevel_eval] in h. unfold vlevel_imax_nat in h.
    pose proof (disj_le xs (sc c (or_introl eq_refl))) as le.
    destruct (vlevel_eval xs (disj c)) eqn:e; [lia|].
    destruct (ih (fun k m => sc k (or_intror m)) ltac:(lia)) as [hi rest].
    split; [exact hi|]. intros k [<-|m]; [lia|exact (rest k m)].
Qed.

Definition decode xs i := 0 <? vlevel_eval xs (pos i).

Theorem extract d f xs : scoped d f ->
  vlevel_eval xs (input d) < vlevel_eval xs (gates f) -> holds (decode xs) f.
Proof.
  intros sc h c m. destruct (gates_high sc h) as [hi all].
  destruct (proj1 (on c xs) (all c m)) as [[i b] [p q]].
  exists (i,b). split; [exact p|]. unfold decode.
  pose proof (@slots d i xs (sc c m _ p)) as t. cbv zeta in t.
  destruct b; cbn [wire fst snd] in *; [now apply Nat.ltb_lt|apply Nat.ltb_ge;lia].
Qed.

(** Every satisfying assignment has a tiny encoding. *)
Definition bit (b:bool) := if b then 1 else 0.
Fixpoint values d (p:nat -> bool) :=
  match d with
  | 0 => []
  | S k => bit (p 0) :: bit (negb (p 0)) :: values k (fun i => p (S i))
  end.
Definition encode d p t := t :: values d p.

Lemma get d p t i : i < d ->
  vlevel_eval (encode d p t) (pos i) = bit (p i) /\
  vlevel_eval (encode d p t) (neg i) = bit (negb (p i)).
Proof.
  revert p i. induction d as [|d ih]; intros p [|i] h; try lia; [now split|].
  unfold pos,neg. replace (S i + S i) with (S (S (i+i))) by lia.
  exact (ih (fun j => p (S j)) i ltac:(lia)).
Qed.

Lemma cheap d p t k : k <= d -> vlevel_eval (encode d p t) (input k) <= 1.
Proof.
  induction k as [|k ih]; intro h; [exact (Nat.le_0_l _)|].
  specialize (ih ltac:(lia)).
  destruct (@get d p t k h) as [l r]. unfold penalty in *.
  cbn [input penalty vlevel_eval]. rewrite l,r.
  destruct (p k); cbn [negb bit vlevel_imax_nat]; lia.
Qed.

Lemma signal d p t f : scoped d f -> holds p f ->
  t <= vlevel_eval (encode d p t) (gates f).
Proof.
  induction f as [|c cs ih]; intros sc sat; [exact (le_n t)|].
  specialize (ih (fun k m => sc k (or_intror m)) (fun k m => sat k (or_intror m))).
  assert (onward : 0 < vlevel_eval (encode d p t) (disj c)).
  { apply on. destruct (sat c (or_introl eq_refl)) as [[i b] [m e]].
    exists (i,b). split; [exact m|].
    destruct (@get d p t i (sc c (or_introl eq_refl) _ m)) as [l r].
    cbn [fst snd] in e. rewrite e in l,r.
    destruct b; cbn [wire fst snd]; [rewrite l|rewrite r]; exact (le_n 1). }
  cbn [gates vlevel_eval]. unfold vlevel_imax_nat.
  destruct (vlevel_eval _ (disj c)); lia.
Qed.

Print Assumptions input_wf.
Print Assumptions output_wf.
Print Assumptions gates_depth.
Print Assumptions output_depth.
Print Assumptions on.
Print Assumptions penalty_le.
Print Assumptions slots.
Print Assumptions disj_le.
Print Assumptions gates_high.
Print Assumptions extract.
Print Assumptions get.
Print Assumptions cheap.
Print Assumptions signal.
