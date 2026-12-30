(** Typed transport of finite comparison trees in the reachable
    singleton theory. A comparison follows variable and constant
    spines, including the recursor at equivalent universe instances.
    The contraction rule requires a certified reduction from a single
    operand in every smaller context, independently of its partner. *)
From Cancel Require Export Recover.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthClosed.
From Reach Require Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := model.
Local Abbreviation cl := (VEnvWF_closed Retract.wf).

Definition Reduce (U : nat) (H : list VExpr) (a b : VExpr) : Prop :=
  forall r G x T, VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
    a = vlift' r x -> VHasType E U G x T ->
    exists y, b = vlift' r y /\ VIsDefEq E U G x y T.

Inductive Compare (U : nat) : list VExpr -> VExpr -> VExpr -> Prop :=
| c_proof G x y P :
    VHasType model U G P (VSort VLZero) ->
    VHasType model U G x P -> VHasType model U G y P ->
    Compare U G x y
| c_wh G x y p q :
    Reduce U G x p ->
    Reduce U G y q ->
    Compare U G p q -> Compare U G x y
| c_sort G u v :
    vlevel_equiv u v -> Compare U G (VSort u) (VSort v)
| c_pi G A B C D :
    VIsDefEqU model U G A C -> VIsDefEqU model U (A :: G) B D ->
    Compare U G A C -> Compare U (A :: G) B D ->
    Compare U G (VForallE A B) (VForallE C D)
| c_lam G A B C D :
    Compare U G A C -> Compare U (A :: G) B D ->
    Compare U G (VLam A B) (VLam C D)
| c_eta_l G A b y :
    Compare U (A :: G) b (VApp (vlift y) (VBVar 0)) ->
    Compare U G (VLam A b) y
| c_eta_r G x A b :
    Compare U (A :: G) (VApp (vlift x) (VBVar 0)) b ->
    Compare U G x (VLam A b)
| c_ctx G x y D :
    VCtxWF model U (D ++ G) ->
    CompareNeutral U (D ++ G) (vliftN (length D) 0 x) (vliftN (length D) 0 y) ->
    Compare U G x y
with CompareNeutral (U : nat) : list VExpr -> VExpr -> VExpr -> Prop :=
| c_var G i : CompareNeutral U G (VBVar i) (VBVar i)
| c_const G c us vs :
    Forall2 vlevel_equiv us vs -> CompareNeutral U G (VConst c us) (VConst c vs)
| c_app G f g a b :
    CompareNeutral U G f g -> Compare U G a b ->
    CompareNeutral U G (VApp f a) (VApp g b).

Scheme Compare_ind2 := Induction for Compare Sort Prop
  with CompareNeutral_ind2 := Induction for CompareNeutral Sort Prop.
Combined Scheme Compare_mutind from Compare_ind2, CompareNeutral_ind2.

Definition Rebuild (U : nat) (H : list VExpr) (p q : VExpr) : Prop :=
  forall r G x y T, VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
    p = vlift' r x -> q = vlift' r y ->
    VHasType E U G x T -> VHasType E U G y T -> VIsDefEq E U G x y T.

Definition RebuildSpine (U : nat) (H : list VExpr) (p q : VExpr) : Prop :=
  forall r G x y, VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
    p = vlift' r x -> q = vlift' r y ->
    VExprWF E U G x -> VExprWF E U G y -> VIsDefEqU E U G x y.

Lemma read_proof {U H x y P} :
  VHasType E U H P (VSort VLZero) ->
  VHasType E U H x P -> VHasType E U H y P -> Rebuild U H x y.
Proof.
  intros hp hx _ r G a b T w wg wh -> -> ta tb.
  assert (big : VHasType E U H (vlift' r T) (VSort VLZero)).
  { destruct (align_type wh hx (VIsDefEq_weak' cl w ta)) as [u h].
    exact (VIsDefEq_refl_r (Rank.align wh hp h)). }
  destruct (VIsDefEq_isType Retract.wf wg ta) as [v ty].
  pose proof (VIsDefEq_weak' cl w ty) as lifted.
  pose proof (Rank.unique wh lifted big) as zero.
  refine (VDF_proofIrrel _ ta tb).
  exact (VDF_defeqDF (@VDF_sortDF E U G v VLZero
    (VIsDefEq_sort_r Retract.wf wg ty) I zero) ty).
Qed.

Lemma read_shifts {U H x y p q} :
  Reduce U H x p -> Reduce U H y q ->
  Rebuild U H p q -> Rebuild U H x y.
Proof.
  intros xz yz ih r G a b T w wg wh -> -> ta tb.
  destruct (xz _ _ _ _ w wg wh eq_refl ta) as [c [pc l]].
  destruct (yz _ _ _ _ w wg wh eq_refl tb) as [d [qd h]].
  exact (VDF_trans l (VDF_trans
    (@ih _ _ _ _ _ w wg wh pc qd (VIsDefEq_refl_r l) (VIsDefEq_refl_r h))
    (VDF_symm h))).
Qed.

Lemma read_types {U H A B r G p q} :
  VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
  VIsType E U G A -> VIsType E U G B ->
  p = vlift' r A -> q = vlift' r B ->
  VIsDefEqU E U H p q -> Rebuild U H p q ->
  SortedEq E U G A B.
Proof.
  intros w wg wh [u ha] [v hb] -> -> eq ih.
  pose proof (align_eq wh (VIsDefEq_weak' cl w ha) eq) as big.
  pose proof (Rank.unique wh (VIsDefEq_weak' cl w hb)
    (VIsDefEq_refl_r big)) as same.
  pose proof (VDF_defeqDF (@VDF_sortDF E U G v u
    (VIsDefEq_sort_r Retract.wf wg hb)
    (VIsDefEq_sort_r Retract.wf wg ha) same) hb) as hb'.
  exists u. exact (@ih _ _ _ _ _ w wg wh eq_refl eq_refl ha hb').
Qed.

Lemma read_pi {U H A B C D} :
  VIsDefEqU E U H A C -> VIsDefEqU E U (A :: H) B D ->
  Rebuild U H A C -> Rebuild U (A :: H) B D ->
  Rebuild U H (VForallE A B) (VForallE C D).
Proof.
  intros eq1 eq2 ih jh r G x y T w wg wh l h tx ty.
  destruct x as [| | | | |a b], y as [| | | | |c d];
    cbn [vlift'] in l, h; try discriminate.
  injection l as -> ->. injection h as -> ->.
  destruct (VHasType_forallE_inv Retract.wf tx) as [ha hb].
  destruct (VHasType_forallE_inv Retract.wf ty) as [hc [v hd]].
  destruct (read_types w wg wh ha hc eq_refl eq_refl eq1 ih) as [u dom].
  pose proof (VIsDefEq_defeqDF_l cl (VDF_symm dom) hd) as moved.
  pose proof (strat_cons wg (VIsDefEq_refl_l dom)) as sg.
  pose proof (strat_cons wh (VIsDefEq_weak' cl w (VIsDefEq_refl_l dom))) as sh.
  destruct (read_types (VCtxLift'_cons a w) sg sh hb (ex_intro _ v moved)
    eq_refl eq_refl eq2 jh) as [s fib].
  exact (align_eq wg tx (ex_intro _ _ (VDF_forallEDF dom fib))).
Qed.

Lemma small_lambda {U G T A b} :
  VCtxWF E U G -> VHasType E U G (VLam A b) T ->
  exists u B, VHasType E U G A (VSort u) /\ VHasType E U (A :: G) b B /\
    SortedEq E U G (VForallE A B) T.
Proof.
  intros wg h. destruct (lambda_path Retract.wf wg h)
    as [B [[u ha] [hb _]]].
  exists u, B. split; [exact ha|]. split; [exact hb|].
  exact (align_type wg (VHasType_lam ha hb) h).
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
  pose proof (Rank.compose wg (ex_intro _ p ab)
    (ex_intro _ q (VDF_symm cd))) as eq.
  destruct (@sorted_pi _ _ _ _ _ _ wg eq) as [[s dom] [t fib]].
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

Lemma read_variable {U H i} :
  RebuildSpine U H (VBVar i) (VBVar i).
Proof.
  intros r G x y w wg wh l h [T tx] _.
  assert (same : x = y).
  { apply (proj1 (vlift'_inj r x y)). now rewrite <- l, <- h. }
  subst y. now exists T.
Qed.

Lemma read_constant {U H c us vs} : Forall2 vlevel_equiv us vs ->
  RebuildSpine U H (VConst c us) (VConst c vs).
Proof.
  intros levels r G x y w wg wh l h tx ty.
  destruct x, y; cbn [vlift'] in l,h; try discriminate.
  injection l as <- <-. injection h as <- <-.
  destruct (VExprWF_const_inv Retract.wf wg tx) as [ci [known [wu len]]].
  destruct (VExprWF_const_inv Retract.wf wg ty) as [_ [_ [wv _]]].
  eexists. exact (@VDF_constDF E U G c ci us vs known wu wv len levels).
Qed.

Lemma read_application {U H f g a b} :
  RebuildSpine U H f g -> Rebuild U H a b ->
  RebuildSpine U H (VApp f a) (VApp g b).
Proof.
  intros ih jh r G x y w wg wh l h tx ty.
  destruct x as [| | |p c| |], y as [| | |q d| |];
    cbn [vlift'] in l,h; try discriminate.
  injection l as -> ->. injection h as -> ->.
  destruct (VExprWF_app_inv Retract.wf wg tx) as [A [B [hp hc]]].
  destruct (VExprWF_app_inv Retract.wf wg ty) as [C [D [hq hd]]].
  pose proof (@ih _ _ _ _ w wg wh eq_refl eq_refl
    (ex_intro _ _ hp) (ex_intro _ _ hq)) as fs.
  pose proof (align_eq wg hp fs) as fg.
  destruct (proj1 (sorted_pi wg (align_type wg hq (VIsDefEq_refl_r fg))))
    as [u dom].
  pose proof (@jh _ _ _ _ _ w wg wh eq_refl eq_refl hc
    (VDF_defeqDF dom hd)) as args.
  eexists. exact (VDF_appDF fg args).
Qed.

Lemma read_context {U H p q D} :
  VCtxWF E U (D ++ H) ->
  RebuildSpine U (D ++ H) (vliftN (length D) 0 p) (vliftN (length D) 0 q) ->
  Rebuild U H p q.
Proof.
  intros wd ih r G x y T w wg wh -> -> tx ty.
  pose proof (@VCtxLiftN_zero (length D) D H eq_refl) as ins.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) ins) as wp.
  pose proof (VCtxLift'_comp w wp) as both.
  apply (align_eq wg tx).
  refine (@ih _ _ _ _ both wg wd _ _ (ex_intro _ _ tx) (ex_intro _ _ ty));
    rewrite vlift'_comp, vlift'_consN_skipN; reflexivity.
Qed.

Lemma read_sort {U H u v} : vlevel_equiv u v ->
  Rebuild U H (VSort u) (VSort v).
Proof.
  intros same r G x y T w wg wh l h tx ty.
  destruct x, y; cbn [vlift'] in l,h; try discriminate.
  injection l as ->. injection h as ->.
  exact (align_eq wg tx (ex_intro _ _ (@VDF_sortDF E U G _ _ (VIsDefEq_sort_inv_l tx)
    (VIsDefEq_sort_inv_l ty) same))).
Qed.

Theorem rebuild_all U :
  (forall G x y, Compare U G x y -> Rebuild U G x y) /\
  (forall G x y, CompareNeutral U G x y -> RebuildSpine U G x y).
Proof.
  apply Compare_mutind.
  - intros G x y P hp hx hy. exact (read_proof hp hx hy).
  - intros G x y p q xz yz _ ih. exact (read_shifts xz yz ih).
  - intros G u v same. exact (read_sort same).
  - intros G A B C D dom fib _ ih _ jh. exact (read_pi dom fib ih jh).
  - intros G A B C D _ ih _ jh. exact (read_lambda jh).
  - intros G A b y _ ih. exact (read_eta ih).
  - intros G x A b _ ih. exact (read_sym (read_eta (read_sym ih))).
  - intros G x y D w _ ih. exact (read_context w ih).
  - intros G i. exact read_variable.
  - intros G c us vs levels. exact (read_constant levels).
  - intros G f g a b _ ih _ jh. exact (read_application ih jh).
Qed.

Definition TreesExist : Prop :=
  forall U H x y, VCtxWF E U H -> VIsDefEqU E U H x y -> Compare U H x y.

Theorem trees_transport : TreesExist -> DownAt.
Proof.
  intros trees U n k G H x y T wg wh w tx ty h.
  rewrite <- !vlift'_consN_skipN in h.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) w) as rename.
  pose proof (@trees _ _ _ _ wh h) as tree.
  exists T.
  exact ((proj1 (rebuild_all U) _ _ _ tree) _ _ _ _ _
    rename wg wh eq_refl eq_refl tx ty).
Qed.

Theorem trees_suffice : TreesExist -> DefEqInjectivity E.
Proof. intro trees. exact (down_at_suffices (trees_transport trees)). Qed.

(** Transport an individual comparison, with no assumption about
    completeness of tree construction for unrelated terms. *)
Theorem transport U r G H x y T :
  VCtxLift' r G H -> VCtxWF E U G -> VCtxWF E U H ->
  VHasType E U G x T -> VHasType E U G y T ->
  Compare U H (vlift' r x) (vlift' r y) -> VIsDefEq E U G x y T.
Proof.
  intros w wg wh tx ty tree.
  exact ((proj1 (rebuild_all U) _ _ _ tree) _ _ _ _ _ w wg wh eq_refl eq_refl tx ty).
Qed.

(** The transport conclusion itself is an exact criterion. It allows
    arbitrary skips in the renaming and gives equality at the supplied
    small type, even if the original comparison used another type. *)
Theorem typed_criterion : DefEqInjectivity E <->
  forall U H p q, VCtxWF E U H -> VIsDefEqU E U H p q -> Rebuild U H p q.
Proof.
  split.
  - intros inj U H p q wh eq r G x y T w wg _ -> -> tx ty.
    exact (align_eq wg tx (proj1 (@VIsDefEqU_weak'_iff E U r G H x y
      Retract.wf inj wh w) eq)).
  - intro read. apply down_at_suffices.
    intros U n k G H x y T wg wh w tx ty eq.
    rewrite <- !vlift'_consN_skipN in eq.
    pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) w) as rename.
    exists T. exact (read U H _ _ wh eq _ _ _ _ _ rename wg wh eq_refl eq_refl tx ty).
Qed.

Print Assumptions Compare_ind2.
Print Assumptions CompareNeutral_ind2.
Print Assumptions Compare_mutind.
Print Assumptions read_proof.
Print Assumptions read_shifts.
Print Assumptions read_types.
Print Assumptions read_pi.
Print Assumptions small_lambda.
Print Assumptions read_lambda.
Print Assumptions eta_typed.
Print Assumptions eta_shift.
Print Assumptions read_eta.
Print Assumptions read_sym.
Print Assumptions read_variable.
Print Assumptions read_constant.
Print Assumptions read_application.
Print Assumptions read_context.
Print Assumptions read_sort.
Print Assumptions rebuild_all.
Print Assumptions trees_transport.
Print Assumptions trees_suffice.
Print Assumptions transport.
Print Assumptions typed_criterion.
