(** Lambda congruence and eta expansion in the smaller context.
    The common target type is allowed to hide the product by conversion.
    The two lambda annotations are aligned by the types of the lambdas. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping SubstTheory PatternConfluence.
From Joint Require Import RecoverTyping Subject SubjectRename StratChain
  StratUnique StratEndpoints StratReduction StrengthReduction StrengthClosed
  EmptyKernel SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

From Joint Require Import Readback.

Lemma small_lambda {U G T A b} :
  VCtxWF E U G -> VHasType E U G (VLam A b) T ->
  exists u B, VHasType E U G A (VSort u) /\ VHasType E U (A :: G) b B /\
    SortedEq E U G (VForallE A B) T.
Proof.
  intros wg h. destruct (lambda_path VEnvWF_empty wg h)
    as [B [[u ha] [hb _]]].
  exists u, B. split; [exact ha|]. split; [exact hb|].
  exact (empty_unique wg (VHasType_lam ha hb) h).
Qed.

Lemma read_lambda {U H A B C D} :
  Rebuild U (A :: H) B D ->
  Rebuild U H (VLam A B) (VLam C D).
Proof.
  intros ih r G x y T w wg wh l h tx ty.
  destruct x as [| | | |a b|], y as [| | | |c d|];
    cbn [vlift'] in l, h; try discriminate.
  injection l as -> ->. injection h as -> ->.
  destruct (small_lambda wg tx) as [u [R [ha [hb [p ab]]]]].
  destruct (small_lambda wg ty) as [v [S [hc [hd [q cd]]]]].
  pose proof (strat_empty_sorted_trans wg (ex_intro _ p ab)
    (ex_intro _ q (VDF_symm cd))) as eq.
  destruct (@empty_sorted_pi _ _ _ _ _ _ wg eq) as [[s dom] [t fib]].
  pose proof (VDF_defeqDF (VDF_symm fib) (VIsDefEq_defeqDF_l cl (VDF_symm dom) hd))
    as moved.
  pose proof (strat_cons wg ha) as sg.
  pose proof (strat_cons wh (VIsDefEq_weak' cl w ha)) as sh.
  pose proof (@ih _ _ _ _ _ (VCtxLift'_cons a w) sg sh eq_refl eq_refl hb moved) as ee.
  exact (VDF_defeqDF ab (VDF_lamDF dom ee)).
Qed.

Definition eta_tail x := VApp (vlift x) (VBVar 0).

Lemma eta_typed {U G A B y} :
  VHasType E U G y (VForallE A B) -> VHasType E U (A :: G) (eta_tail y) B.
Proof.
  intro h.
  pose proof (@VHasType_app E U (A :: G) (vlift y) (VBVar 0)
    (vlift A) (vliftN 1 1 B) (VIsDefEq_weak A cl h) (VDF_bvar (VLookupZero A G))) as at_z.
  unfold vinst0 in at_z. now rewrite vinst_vliftN_bvar0 in at_z.
Qed.

Lemma eta_shift r y : eta_tail (vlift' r y) = vlift' (VLCons r) (eta_tail y).
Proof.
  unfold eta_tail. cbn [vlift']. rewrite vlift'_cons_vlift. reflexivity.
Qed.

Lemma read_eta {U H A b y} :
  Rebuild U (A :: H) b (eta_tail y) -> Rebuild U H (VLam A b) y.
Proof.
  intros ih r G x z T w wg wh l -> tx tz.
  destruct x as [| | | |a body|]; cbn [vlift'] in l; try discriminate.
  injection l as -> ->.
  destruct (small_lambda wg tx) as [u [R [ha [hb [s eq]]]]].
  pose proof (VDF_defeqDF (VDF_symm eq) tz) as fun_z.
  pose proof (strat_cons wg ha) as sg.
  pose proof (strat_cons wh (VIsDefEq_weak' cl w ha)) as sh.
  pose proof (@ih _ _ _ _ _ (VCtxLift'_cons a w) sg sh eq_refl (eta_shift r z)
    hb (eta_typed fun_z)) as ee.
  exact (VDF_defeqDF eq (VDF_trans (VDF_lamDF ha ee) (VDF_eta fun_z))).
Qed.

Lemma read_sym {U H x y} : Rebuild U H x y -> Rebuild U H y x.
Proof.
  intros ih r G a b T w wg wh l h ta tb.
  exact (VDF_symm (@ih _ _ _ _ _ w wg wh h l tb ta)).
Qed.

Print Assumptions small_lambda.
Print Assumptions read_lambda.
Print Assumptions eta_typed.
Print Assumptions read_eta.
Print Assumptions read_sym.
