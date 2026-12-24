(** Outside the alias grammar, one extra use of the preceding
    function in each body turns linear unfolding into exponential work.
    Only LeanPort is imported. *)
From Stdlib Require Import List NArith Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition arrow a := EPi NameAnon BDefault a a.
Definition I := ELam NameAnon BDefault B (EBVar 0).
Definition C := arrow B.
Definition T := arrow C.
Definition key n := NameNum NameAnon (N.of_nat n).
Definition call n x := EApp (EConst (key n) []) x.
Definition value n := ELam NameAnon BDefault C
  (match n with 0=>EBVar 0 | S j=>call j (call j (EBVar 0)) end).
Definition node n :=
  Build_declaration (key n) [] T (Some (value n)) DDefinition HintOpaque.
Definition request n := InputDefinition HintOpaque (key n) [] T (value n) InputSafe.
Definition requests n := map request (seq 0 (S n)).
Definition table n := map node (rev (seq 0 (S n))).
Definition available env n := forall j,j<=n -> find_decl (key j) env=Some (node j).

Lemma distinct i j : i<>j -> name_eqb (key i) (key j)=false.
Proof.
  intro neq. destruct (name_eqb (key i) (key j)) eqn:e;[|reflexivity].
  exfalso. apply name_eqb_eq in e. injection e as eq. apply neq. now apply Nat2N.inj.
Qed.
Lemma installed n : available (table n) n.
Proof.
  induction n as [|n ih];intros j le.
  - assert (j=0) by lia. now subst.
  - unfold table. rewrite seq_S,rev_app_distr,Nat.add_0_l.
    change ((if name_eqb (key j) (key (S n)) then Some (node (S n))
      else find_decl (key j) (table n))=Some (node j)).
    destruct (Nat.eq_dec j (S n)) as [->|neq].
    + now rewrite name_eqb_refl.
    + rewrite distinct by assumption. apply ih. lia.
Qed.

Definition start (beta:bool) t := if beta then EApp (value 0) t else t.
Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context) (f:nat).
Let step:=whnf_round_step (checker_mode mode (S (S f)) env ps) (S (S f)) env ps g.

Lemma core j d t : find_decl (key j) env=Some (node j) ->
  whnf_core_step (checker_mode mode (S d) env ps) (S d) env ps false g (call j t)=Accept (call j t).
Proof.
  intro hit.
  assert (head:whnf_core_method (checker_mode mode (S d) env ps) false g (EConst (key j) [])=
    Accept (EConst (key j) [])).
  { change ((_ <- get_constant env ps (key j) [] ;; Accept (EConst (key j) []))=Accept (EConst (key j) [])).
    unfold get_constant. rewrite hit. reflexivity. }
  cbn [call whnf_core_step core_spine]. rewrite head. cbn [Syntax.bind core_apps fold_left].
  unfold core_reduce_quotient,core_reduce_recursor. cbn [core_spine]. rewrite hit. reflexivity.
Qed.

Lemma first j t b : find_decl (key j) env=Some (node j) ->
  step (start b (call j t))=Accept (WhnfContinue (EApp (value j) t)).
Proof.
  intro hit. unfold step,whnf_round_step.
  assert (eq:whnf_core_step (checker_mode mode (S (S f)) env ps) (S (S f)) env ps false g
    (start b (call j t))=Accept (call j t)).
  { destruct b;[exact (@core j f t hit)|exact (@core j (S f) t hit)]. }
  rewrite eq. cbn [Syntax.bind].
  assert (hook:core_reduce_native (call j t)=Accept None) by (destruct t;reflexivity).
  rewrite hook. cbn [Syntax.bind].
  unfold core_reduce_nat. cbn [call core_spine]. rewrite hit.
  change (finish_whnf_unfold env ps (call j t)=Accept (WhnfContinue (EApp (value j) t))).
  unfold finish_whnf_unfold,core_unfold,get_constant. cbn [call core_spine]. rewrite hit. reflexivity.
Qed.

Lemma double j t : find_decl (key j) env=Some (node j) ->
  step (EApp (value (S j)) t)=step (call j (call j t)).
Proof.
  intro hit. unfold step,whnf_round_step. rewrite (@core j (S f) (call j t) hit).
  change (whnf_core_step _ _ _ _ _ _ (EApp (value (S j)) t)) with
    (whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g (call j (call j t))).
  now rewrite (@core j f (call j t) hit).
Qed.

Fixpoint work j := match j with 0=>1 | S n=>S (work n+work n) end.
Definition price t d := forall b m, run_whnf_rounds m step (start b t)=
  if d<?m then Accept I else Decline OutOfFuel.

Lemma initial : price I 0.
Proof. intros [] [];reflexivity. Qed.

Lemma shift t d : price t d -> forall m,
  run_whnf_rounds m step (EApp (value 0) t)=if d<?m then Accept I else Decline OutOfFuel.
Proof. exact (fun hit=>hit true). Qed.

Lemma duplicate j t d : find_decl (key j) env=Some (node j) ->
  price (call j (call j t)) d -> forall m,
  run_whnf_rounds m step (EApp (value (S j)) t)=if d<?m then Accept I else Decline OutOfFuel.
Proof.
  intros hit ok [|m];[reflexivity|]. rewrite <- (ok false (S m)).
  cbn [run_whnf_rounds start]. now rewrite double.
Qed.

Theorem compose j : available env j -> forall t d,
  price t d -> price (call j t) (work j+d).
Proof.
  induction j as [|j ih];intros ok t d input b [|m];try reflexivity;
    cbn [run_whnf_rounds];rewrite first by (apply ok;lia);cbn [Syntax.bind].
  - exact (shift input m).
  - specialize (ih ltac:(intros k le;apply ok;lia)).
    pose proof (ih _ _ (ih _ _ input)) as twice.
    rewrite (@duplicate j t _ (ok _ (Nat.le_succ_diag_r _)) twice m).
    cbn [work Nat.add]. now rewrite Nat.add_assoc.
Qed.
End Run.

Theorem exact j mode f :
  whnf_method (checker_mode mode (S (S (S f))) (table j) []) empty_context (call j I)=
    if work j<?whnf_round_limit mode then Accept I else Decline OutOfFuel.
Proof.
  pose proof (@compose mode (table j) [] empty_context f j (@installed j) I 0
    (@initial mode (table j) [] empty_context f)) as cost.
  rewrite Nat.add_0_r in cost. exact (cost false (whnf_round_limit mode)).
Qed.

Lemma exponential j : S (work j)=2^(S j).
Proof. induction j;[reflexivity|]. rewrite Nat.pow_succ_r'. cbn [work]. lia. Qed.

Lemma installed_seventeen : check_declarations 2 [] (requests 16)=Accept (table 16).
Proof. vm_compute. reflexivity. Qed.
Lemma checked_seventeen : check 2 (table 16) [] empty_context (call 16 I) C=Accept tt.
Proof. vm_compute. reflexivity. Qed.

Lemma small mode f : f<3 ->
  whnf_method (checker_mode mode f (table 16) []) empty_context (call 16 I)=Decline OutOfFuel.
Proof. intros le. destruct f as [|[|[|f]]];try lia;destruct mode;vm_compute;reflexivity. Qed.

Lemma limits : (work 16<?normal_whnf_rounds)=false /\ (work 16<?eager_whnf_rounds)=true.
Proof. split;vm_compute;reflexivity. Qed.

Theorem separation :
  check_declarations 2 [] (requests 16)=Accept (table 16) /\
  check 2 (table 16) [] empty_context (call 16 I) C=Accept tt /\
  (forall f, whnf f (table 16) [] empty_context (call 16 I)=Decline OutOfFuel) /\
  (forall f, whnf_method (checker_mode EagerReduction f (table 16) []) empty_context (call 16 I)=
    if 3<=?f then Accept I else Decline OutOfFuel).
Proof.
  split;[exact installed_seventeen|]. split;[exact checked_seventeen|].
  assert (bridge:forall f,whnf f (table 16) [] empty_context (call 16 I)=
    whnf_method (checker_mode NormalReduction f (table 16) []) empty_context (call 16 I)).
  { intros [|f];reflexivity. }
  split.
  - intro f. rewrite bridge. destruct f as [|[|[|f]]];try (apply small;lia).
    rewrite exact. change ((if work 16<?normal_whnf_rounds then Accept I else Decline OutOfFuel)=Decline OutOfFuel).
    now rewrite (proj1 limits).
  - intros [|[|[|f]]];try (apply small;lia).
    rewrite exact. change ((if work 16<?eager_whnf_rounds then Accept I else Decline OutOfFuel)=Accept I).
    now rewrite (proj2 limits).
Qed.

Print Assumptions distinct.
Print Assumptions installed.
Print Assumptions core.
Print Assumptions first.
Print Assumptions double.
Print Assumptions initial.
Print Assumptions shift.
Print Assumptions duplicate.
Print Assumptions compose.
Print Assumptions exact.
Print Assumptions exponential.
Print Assumptions installed_seventeen.
Print Assumptions checked_seventeen.
Print Assumptions small.
Print Assumptions limits.
Print Assumptions separation.
