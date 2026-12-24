(** A binary word steers turns below two fixed outer forks. Each
    bit costs one fork, without changing either extreme depth. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LimitGate BodyChecks ShapeBase ShapeDecl ShapeDeclExact
  MotiveDeclHistory.
From Joint Require Import ShapeHistory.
From Joint Require Import ShapeHistoryFuture ShapeHistoryApart.
From Joint Require ShapeAlphaBase ShapeAlphaSharp ShapeAlphaRange ShapeInfer MotiveDeclFuture.

Fixpoint turns (w:list bool) :=
  match w with
  | [] => fork leaf leaf
  | b::xs => if b then fork leaf (turns xs) else fork (turns xs) leaf
  end.
Definition code w := fork leaf (fork (turns w) leaf).

Fixpoint decode t :=
  match t with
  | fork leaf (fork x y as p) => true :: decode p
  | fork (fork x y as p) leaf => false :: decode p
  | _ => []
  end.

Lemma inverse w : decode (turns w) = w.
Proof.
  induction w as [|b w ih];[reflexivity|].
  assert (step : decode (turns (b :: w)) = b :: decode (turns w))
    by (destruct b;destruct w as [|[] w];reflexivity).
  now rewrite step,ih.
Qed.

Lemma unique w z : code w = code z -> w = z.
Proof.
  unfold code. intro h. injection h as eq.
  now rewrite <-(inverse w),<-(inverse z),eq.
Qed.

Lemma sizes w :
  ShapeAlphaSharp.forks (turns w) = S (length w) /\ depth (turns w) = S (length w).
Proof.
  induction w as [|[] w ih];[now split| |];
    cbn [ShapeAlphaSharp.forks turns depth length];lia.
Qed.

Theorem parameters w :
  ShapeAlphaSharp.forks (code w) = 3+length w /\
  depth (code w) = 3+length w /\
  left_depth (code w) = 1 /\ right_depth (code w) = 2.
Proof.
  pose proof (sizes w). unfold code. cbn [ShapeAlphaSharp.forks depth left_depth right_depth]. lia.
Qed.

Theorem inference_fee w k : ShapeInfer.price (code w) k =
  Nat.max (Nat.max 9 (5+k)) (length w - 18).
Proof.
  rewrite ShapeAlphaRange.formula. unfold infer_cost.
  destruct (parameters w) as [size [high [_ right]]].
  pose proof (ShapeAlphaRange.range (code w)).
  pose proof (ShapeAlphaSharp.miss (code w)). lia.
Qed.

Fixpoint words n :=
  match n with
  | 0 => [[]]
  | S k => map (cons false) (words k) ++ map (cons true) (words k)
  end.

Lemma count n : length (words n) = 2 ^ n.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [words]. rewrite length_app,!length_map,ih. cbn [Nat.pow]. lia.
Qed.

Lemma coverage n w : In w (words n) <-> length w = n.
Proof.
  revert w. induction n as [|n ih];intros [|b w].
  - cbn. tauto.
  - cbn. split;[intros [bad|[]];discriminate|discriminate].
  - cbn [words]. rewrite in_app_iff,!in_map_iff.
    split;[intros [[x [bad _]]|[x [bad _]]]|];discriminate.
  - cbn [words length]. rewrite in_app_iff,!in_map_iff.
    split.
    + intros [[x [eq hit]]|[x [eq hit]]];injection eq as _ <-;apply ih in hit;lia.
    + intro e. destruct b;[right|left];exists w;split;try reflexivity;apply ih;lia.
Qed.

Lemma separate A n (f:list bool -> A) :
  (forall w z, f w = f z -> w = z) -> NoDup (map f (words n)).
Proof.
  revert f. induction n as [|n ih];intros f inject.
  - constructor;[intro h;inversion h|constructor].
  - cbn [words]. rewrite map_app,!map_map. apply NoDup_app.
    + apply ih. intros w z h. now injection (inject _ _ h).
    + apply ih. intros w z h. now injection (inject _ _ h).
    + intros e left right. apply in_map_iff in left,right.
      destruct left as (m & <- & _),right as (w & eq & _).
      discriminate (inject _ _ eq).
Qed.

(** In each history every Church choice agrees. Only the mismatch
    between two arrow trees can prevent certification. *)
Definition sample p u d w := extend p (code u) d (code w) 0 d 0 d.
Definition pool p u d := map (sample p u d) (words (length u)).

Lemma scans p ts u d : scan p = Some ts ->
  NoDup (map scan (pool p u d)) /\ length (pool p u d) = 2 ^ length u.
Proof.
  intro ok. unfold pool. split;[|now rewrite length_map,count].
  rewrite map_map. apply separate. intros w z eq. apply unique.
  exact (scan_shape ok eq).
Qed.

Lemma present p u d : In (sample p u d u) (pool p u d).
Proof. apply in_map. apply coverage. reflexivity. Qed.

Theorem uniform p ts u d w : scan p = Some ts ->
  let a := sample p u d u in let z := sample p u d w in
  map signature z = map signature a /\ rebuild z = rebuild a /\ rules z = rules a.
Proof.
  intro ok. exact (same_outputs (code u) d (code w) 0 d 0 d ok).
Qed.

Lemma must_match p ts u d w : scan p = Some ts -> realizable (sample p u d w) -> w = u.
Proof.
  intros ok real. apply (MotiveDeclFuture.no_repair ok) in real.
  apply unique. exact (proj1 (proj1 (validate opaque (code u) d (code w) 0 d 0 d
    ltac:(discriminate)) real)).
Qed.

Theorem many p ts u d : scan p = Some ts -> certifiable (sample p u d u) ->
  let a := sample p u d u in let batch := pool p u d in
  length batch = 2 ^ length u /\ NoDup (map scan batch) /\ In a batch /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
    forall z, In z batch ->
      map signature z = map signature a /\ rules z = rules a /\
      rebuild z = Some F /\ corresponds z F /\
      (realizable z <-> z = a) /\ (reaches z F <-> z = a).
Proof.
  intros ok cert a batch.
  destruct (scans u d ok) as [diff size]. refine (conj size (conj diff (conj (present p u d) _))).
  destruct cert as (tr & F & c). destruct (recover c) as [built [_ sound]].
  exists F. split;[exact (VEnvDeclsWF_to_VEnvWF (history c))|]. split;[exact sound|].
  intros z member. apply in_map_iff in member. destruct member as (w & <- & hit).
  destruct (uniform u d w ok) as [sg [same eq]].
  assert (r : rebuild (sample p u d w) = Some F) by now rewrite same.
  refine (conj sg (conj eq (conj r (conj (rebuild_exact r) _)))).
  assert (force : realizable (sample p u d w) -> sample p u d w = a).
  { intro valid. now rewrite (must_match ok valid). }
  split;split.
  - exact force.
  - intros ->. apply realize. now exists tr,F.
  - intros [tr' c']. apply force,realize. now exists tr',F.
  - intros ->. now exists tr.
Qed.

Corollary unconditional u d :
  NoDup (map scan (pool [] u d)) /\ length (pool [] u d) = 2 ^ length u /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
    forall z, In z (pool [] u d) ->
      map signature z = map signature (sample [] u d u) /\
      rules z = rules (sample [] u d u) /\
      rebuild z = Some F /\ corresponds z F /\
      (realizable z <-> z = sample [] u d u) /\
      (reaches z F <-> z = sample [] u d u).
Proof.
  assert (valid : certifiable (sample [] u d u)).
  { apply (proj2 (good_certificate opaque (code u) 0 d 0 d d ltac:(discriminate))). auto. }
  destruct (@many [] [] u d eq_refl valid) as [size [diff [_ all]]].
  exact (conj diff (conj size all)).
Qed.

Print Assumptions inverse.
Print Assumptions unique.
Print Assumptions sizes.
Print Assumptions parameters.
Print Assumptions inference_fee.
Print Assumptions count.
Print Assumptions coverage.
Print Assumptions separate.
Print Assumptions scans.
Print Assumptions present.
Print Assumptions uniform.
Print Assumptions must_match.
Print Assumptions many.
Print Assumptions unconditional.
