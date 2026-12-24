(** An admitted history of arbitrary length. A final identity
    function asks for exact conversion across adjacent aliases. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Primitives Declarations SemanticModel EnvDeclTheory.
From Joint Require Import SingletonBridge PrefixMatch PrefixMatchBridge
  PrefixMatchAlias PrefixMatchStream CrossBase BodyCalc BodyOrder ConvertSweep
  Expose AutoGate AutoAdmit LazyCompare LazyInfer LazyAdmit LazyBatch LazyHints LazyCost.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition input p n := InputDefinition (hint p n) (key n) [] target (value n) InputSafe.
Fixpoint inputs p n := match n with
  | 0 => []
  | S i => inputs p i ++ [input p i]
  end.

Lemma name_ok p n : plain_name (ladder p n) (key n) = true.
Proof. unfold plain_name. rewrite free. reflexivity. Qed.

Lemma inferred p n i b k g : i <= n ->
  calc route b k (ladder p n) [] g (value i) = Some target.
Proof.
  destruct i;intro le;[reflexivity|].
  cbn [calc value grade]. now rewrite get by lia.
Qed.

Lemma sort_ok ds k g u : check_level [] u = Accept tt ->
  view (maximal ds) (S k) ds [] g (Some (ESort u)) = Some (ESort u).
Proof.
  intro h. unfold view,RunHeadGate.gate. rewrite stable.
  change (match whnf_method (checker (S k) ds []) g (ESort u) with
          | Accept a => Some a | _ => None end = Some (ESort u)).
  now rewrite whnf_sort by exact h.
Qed.

Lemma scoped_value i d : scoped d (value i) = true.
Proof. destruct i;reflexivity. Qed.

Lemma one_step p n b k :
  one route b k (ladder p n) (input p n) = Some (ladder p (S n)).
Proof.
  cbn [one input]. unfold forecast,ready,header,body.
  rewrite name_ok,scoped_value,inferred by lia.
  change (calc route b k (ladder p n) [] empty_context target)
    with (Some (ESort (LSucc (LSucc LZero)))).
  rewrite sort_ok by reflexivity. destruct b;reflexivity.
Qed.

Lemma append b k xs ys ds mid :
  preflight b k ds xs = Some mid ->
  preflight b k ds (xs ++ ys) = preflight b k mid ys.
Proof.
  unfold preflight. revert ds. induction xs as [|a xs ih];intros ds.
  - now injection 1 as <-.
  - cbn [app prepare]. destruct (one _ _ _ _ a);[apply ih|discriminate].
Qed.

Theorem prefix p n b k :
  preflight b k [] (inputs p n) = Some (ladder p n).
Proof.
  induction n;[reflexivity|]. cbn [inputs]. rewrite (append _ IHn).
  unfold preflight. cbn [prepare]. now rewrite one_step.
Qed.

Theorem history_at_two p n :
  check_declarations 2 [] (inputs p n) = Accept (ladder p n) /\
  chunks (ladder p n) /\ exists tr E, length tr = n /\ certified (ladder p n) tr E /\
  rebuild (ladder p n) = Some E /\ corresponds (ladder p n) E /\ sound E.
Proof.
  assert (size : length (inputs p n) = n).
  { induction n;[reflexivity|]. cbn [inputs]. rewrite length_app,IHn. cbn. lia. }
  pose proof (from_empty lazy_reliable (prefix p n 0 0)) as h. now rewrite size in h.
Qed.


Lemma collapse p n i k : i <= n -> i <= k ->
  walk k (ladder p n) [] (value i) = value 0.
Proof.
  revert k. induction i;intros [|k] lt le;try reflexivity;try lia.
  cbn [walk]. assert (e : BodyOrder.advance (ladder p n) [] (value (S i)) = Some (value i)).
  { unfold BodyOrder.advance. rewrite exposes by lia. reflexivity. }
  rewrite e. apply IHi;lia.
Qed.

Lemma sweep_all p n i : i <= n -> sweep (ladder p n) [] (value i) = value 0.
Proof.
  assert (length (ladder p n) = n) by (induction n;[reflexivity|cbn [length ladder];lia]).
  intro le. destruct i;[reflexivity|]. apply (@collapse p n (S i) (length (ladder p n)));lia.
Qed.

Definition pi i j := EPi NameAnon BDefault (value (S i)) (value j).
Definition identity i := ELam NameAnon BDefault (value (S i)) (EBVar 0).
Definition request i :=
  InputDefinition HintAbbrev (key (S i)) [] (pi i i) (identity i) InputSafe.
Definition output p i :=
  entry (definition HintAbbrev) (key (S i)) [] (pi i i) (identity i) :: ladder p (S i).
Definition sequence p i := inputs p (S i) ++ [request i].

Lemma semantic p i b :
  meet (S b) (ladder p (S i)) [] (pi i (S i)) (pi i i) = true.
Proof.
  cbn [meet]. destruct (expr_eqb _ _);[reflexivity|]. apply direct.
  unfold pi. cbn [sweep]. rewrite !sweep_all by lia. reflexivity.
Qed.

Lemma skip i : core_alpha_eq (pi i (S i)) (pi i i) = false.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:e;[|reflexivity].
  apply core_alpha_sound in e. unfold pi in e. cbn [expr_eqb] in e.
  assert (bad : expr_eqb (value (S i)) (value i) = false).
  { destruct i;[reflexivity|]. change (name_eqb (key (S i)) (key i) && true = false).
    now rewrite distinct by lia. }
  rewrite bad,andb_false_r in e. discriminate.
Qed.

Lemma domain p i n g :
  route NormalReduction (S n) (ladder p (S i)) [] g (value (S i)) (value (S i)) = true.
Proof. cbn [route]. now rewrite reflexive. Qed.

Lemma conversion p i n g :
  route NormalReduction (S (S n)) (ladder p (S i)) [] g (pi i (S i)) (pi i i) = true <->
  S (depth p i) <= S (S n).
Proof.
  change ((if core_alpha_eq (pi i (S i)) (pi i i) then true else
     route NormalReduction (S n) (ladder p (S i)) [] g (value (S i)) (value (S i)) &&
     route NormalReduction (S n) (ladder p (S i)) [] (push_binding g (value (S i)) None)
       (value (S i)) (value i)) = true <-> S (depth p i) <= S (S n)).
  rewrite skip,domain. cbn [andb]. rewrite exact_route by lia. lia.
Qed.

Lemma selected p i b k :
  one route (S b) k (ladder p (S i)) (request i) =
    if S (depth p i) <=? S (S k) then Some (output p i) else None.
Proof.
  cbn [one request]. unfold forecast,ready,header,body.
  rewrite name_ok.
  assert (ty : calc route (S b) k (ladder p (S i)) [] empty_context (pi i i) =
    Some (ESort (LIMax (LSucc LZero) (LSucc LZero)))).
  { unfold pi. cbn [calc]. rewrite !inferred by lia.
    unfold target. rewrite !sort_ok by reflexivity. reflexivity. }
  assert (term : calc route (S b) k (ladder p (S i)) [] empty_context (identity i) =
    Some (pi i (S i))).
  { unfold identity. cbn [calc]. rewrite inferred by lia.
    unfold target. rewrite sort_ok by reflexivity. reflexivity. }
  rewrite ty,term,sort_ok,semantic by reflexivity.
  assert (scope : scoped 0 (pi i i) = true).
  { unfold pi. cbn [scoped]. now rewrite !scoped_value. }
  rewrite scope. destruct (route NormalReduction _ _ _ _ _ _) eqn:r,
    (Nat.leb_spec (S (depth p i)) (S (S k)));try reflexivity.
  - apply conversion in r. lia.
  - rewrite (proj2 (conversion p i k empty_context) (ltac:(assumption))) in r. discriminate.
Qed.


Theorem prepared p i b k :
  preflight (S b) k [] (sequence p i) =
    if S (depth p i) <=? S (S k) then Some (output p i) else None.
Proof.
  unfold sequence. rewrite (append _ (prefix p (S i) (S b) k)).
  unfold preflight. cbn [prepare]. rewrite selected.
  now destruct (S (depth p i) <=? S (S k)).
Qed.

Lemma descent p i k :
  defeq (S (S k)) (ladder p (S i)) [] empty_context (pi i (S i)) (pi i i) =
  defeq (S k) (ladder p (S i)) [] (push_binding empty_context (value (S i)) None)
    (value (S i)) (value i).
Proof.
  unfold defeq,pi. cbn [core_supported]. rewrite !supported. cbn [andb].
  rewrite head_step_eq. unfold defeq_step,core_quick. cbv zeta.
  fold (pi i (S i)) (pi i i). rewrite skip.
  unfold pi. cbn [inference_only defeq_method].
  change (defeq_step (checker_mode NormalReduction k (ladder p (S i)) [])
    k (ladder p (S i)) [] empty_context (value (S i)) (value (S i)))
    with (defeq_method (checker (S k) (ladder p (S i)) []) empty_context
      (value (S i)) (value (S i))).
  rewrite defeq_alpha by apply reflexive.
  cbn [Syntax.bind]. destruct (defeq_method _ _ _ _) as [[]| |];reflexivity.
Qed.

Lemma fails p i k : S (S k) < S (depth p i) ->
  admit (S (S k)) (ladder p (S i)) (request i) = Decline OutOfFuel.
Proof.
  intro lt.
  assert (v : forall j bs, j <= S i ->
     grade core_alpha_eq (ladder p (S i)) [] bs (value j) = Some target).
  { intros [|j] bs le;[reflexivity|]. cbn [grade value]. now rewrite get by lia. }
  assert (ty : grade core_alpha_eq (ladder p (S i)) [] [] (pi i i) =
     Some (ESort (LIMax (LSucc LZero) (LSucc LZero)))).
  { unfold pi. cbn [grade]. rewrite !v by lia. reflexivity. }
  assert (tm : grade core_alpha_eq (ladder p (S i)) [] [] (identity i) =
     Some (pi i (S i))).
  { unfold identity. cbn [grade]. rewrite v by lia. reflexivity. }
  pose proof (@BodyCalc.fast k _ _ _ empty_context _ ty) as infer_ty.
  pose proof (@BodyCalc.fast k _ _ _ empty_context _ tm) as infer_tm.
  assert (scope : scoped 0 (pi i i) = true).
  { unfold pi. cbn [scoped]. now rewrite !scoped_value. }
  assert (run : check (S (S k)) (ladder p (S i)) [] empty_context (identity i) (pi i i) =
                  Decline OutOfFuel).
  { unfold check,sort_of. rewrite infer_tm. unfold infer in infer_ty. rewrite infer_ty.
    cbn [Syntax.bind]. rewrite whnf_sort by reflexivity.
    cbn [Syntax.bind]. rewrite descent,compare by lia.
    destruct (Nat.leb_spec (depth p i) (S k));[lia|reflexivity]. }
  unfold request,admit,check_header. rewrite free,scope,infer_ty,run. reflexivity.
Qed.


Lemma compose f xs ys ds mid :
  check_declarations f ds xs = Accept mid ->
  check_declarations f ds (xs ++ ys) = check_declarations f mid ys.
Proof.
  revert ds. induction xs as [|a xs ih];intros ds.
  - now injection 1 as <-.
  - cbn [app check_declarations]. destruct (admit _ _ _);[apply ih|discriminate..].
Qed.

Lemma install_one p n : admit 1 (ladder p n) (input p n) = Accept (ladder p (S n)).
Proof.
  assert (body : infer 1 (ladder p n) [] empty_context (value n) = Accept target)
    by (apply typed;lia).
  unfold input,admit,check_header,check. rewrite free,scoped_value,body. reflexivity.
Qed.

Lemma install p n :
  check_declarations 1 [] (inputs p n) = Accept (ladder p n).
Proof.
  induction n;[reflexivity|]. cbn [inputs]. rewrite (compose _ IHn).
  cbn [check_declarations]. now rewrite install_one.
Qed.

Lemma fails_first xs ys ds : check_declarations 0 ds xs = Decline OutOfFuel ->
  check_declarations 0 ds (xs ++ ys) = Decline OutOfFuel.
Proof.
  revert ds. induction xs;intros ds h;[discriminate|].
  cbn [check_declarations app] in *. destruct (admit _ _ _);try exact h. now apply IHxs.
Qed.

Lemma no_budget p n :
  check_declarations 0 [] (inputs p (S n)) = Decline OutOfFuel.
Proof.
  induction n;[reflexivity|].
  change (check_declarations 0 [] (inputs p (S n) ++ [input p (S n)]) = Decline OutOfFuel).
  now apply fails_first.
Qed.

Theorem run p i f :
  check_declarations f [] (sequence p i) =
    if S (depth p i) <=? f then Accept (output p i) else Decline OutOfFuel.
Proof.
  destruct f as [|[|k]].
  - apply fails_first,no_budget.
  - unfold sequence. rewrite (compose _ (install p (S i))).
    cbn [check_declarations]. unfold request,admit,check_header. rewrite free.
    assert (scope : scoped 0 (pi i i) = true).
    { unfold pi. cbn [scoped]. now rewrite !scoped_value. }
    rewrite scope,infer_step_eq. unfold pi. cbn [infer_step value]. rewrite get by lia.
    destruct p,i;reflexivity.
  - destruct (Nat.leb_spec (S (depth p i)) (S (S k))) as [le|lt].
    + assert (h : preflight 1 k [] (sequence p i) = Some (output p i)).
      { rewrite prepared. now rewrite (proj2 (Nat.leb_le _ _) le). }
      exact (proj1 (from_empty lazy_reliable h)).
    + unfold sequence. rewrite (compose _ (proj1 (from_empty lazy_reliable
        (prefix p (S i) 0 k)))).
      cbn [check_declarations]. now rewrite fails by lia.
Qed.

Theorem separation i :
  check_declarations 5 [] (sequence true (i+3)) = Accept (output true (i+3)) /\
  check_declarations (i+5) [] (sequence false (i+3)) = Decline OutOfFuel /\
  check_declarations (i+6) [] (sequence false (i+3)) = Accept (output false (i+3)).
Proof.
  rewrite !run. unfold depth,rounds. split;[reflexivity|].
  assert (e : S (Nat.max 4 (S (S (i+3)))) = i+6) by lia.
  rewrite e,Nat.leb_refl. destruct (Nat.leb_spec (i+6) (i+5));[lia|auto].
Qed.


Theorem invariant p i f : S (depth p i) <= f ->
  check_declarations f [] (sequence p i) = Accept (output p i) /\
  chunks (output p i) /\ exists tr E, length tr = i+2 /\ certified (output p i) tr E /\
  rebuild (output p i) = Some E /\ corresponds (output p i) E /\ sound E.
Proof.
  intro le. destruct f as [|[|k]];try (unfold depth in le;lia).
  assert (h : preflight 1 k [] (sequence p i) = Some (output p i)).
  { rewrite prepared. now rewrite (proj2 (Nat.leb_le _ _) le). }
  assert (size : length (sequence p i) = i+2).
  { assert (all : forall n, length (inputs p n) = n).
    { induction n;[reflexivity|]. cbn [inputs]. rewrite length_app,IHn. cbn. lia. }
    unfold sequence. rewrite length_app,all. cbn. lia. }
  pose proof (from_empty lazy_reliable h) as ok. now rewrite size in ok.
Qed.

Print Assumptions name_ok.
Print Assumptions inferred.
Print Assumptions sort_ok.
Print Assumptions scoped_value.
Print Assumptions one_step.
Print Assumptions append.
Print Assumptions prefix.
Print Assumptions history_at_two.
Print Assumptions collapse.
Print Assumptions sweep_all.
Print Assumptions semantic.
Print Assumptions skip.
Print Assumptions domain.
Print Assumptions conversion.
Print Assumptions selected.
Print Assumptions prepared.
Print Assumptions descent.
Print Assumptions fails.
Print Assumptions compose.
Print Assumptions install_one.
Print Assumptions install.
Print Assumptions fails_first.
Print Assumptions no_budget.
Print Assumptions run.
Print Assumptions separation.
Print Assumptions invariant.
