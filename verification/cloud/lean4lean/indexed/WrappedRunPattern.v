(** A single Direct iota rule in LeanPort's pattern language. The
    recursor prefix takes M, m, i. Dispatch uses the field P of C P
    and does not compare i with P. There is no ambient typing premise
    on the raw steps. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
From Joint Require Import IndexedDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition operator := vpattern_varN (VPConst nameF) 3.
Definition ctor := vpattern_varN (VPConst nameC) 1.
Definition lhs := VPApp operator ctor.
Definition rhs : VPatternRHS lhs :=
  VRHS_app (@VRHS_var lhs (inl (Some None))) (@VRHS_var lhs (inr None)).
Inductive pat : VPatRel :=
| active : @pat lhs (rhs, VCheck_true).

Definition partial us M m i :=
  VApp (VApp (VApp (VConst nameF us) M) m) i.
Definition cons vs P := VApp (VConst nameC vs) P.

Lemma major f :
  VIsMajorPremise pat f <-> exists us M m i, f = partial us M m i.
Proof.
  split.
  - intros [p [[r hit] [p1 [p2 [sub [ls [env h]]]]]]].
    destruct hit. inversion sub as [|? ? left|? ? right|];subst.
    + destruct f as [| | |f i| |]; try contradiction.
      destruct h as [_ h].
      destruct f as [| | |f m| |]; try contradiction.
      destruct h as [_ h].
      destruct f as [| | |f M| |]; try contradiction.
      destruct h as [_ h].
      destruct f as [| |c us| | |];try contradiction.
      destruct h as [<- _]. now exists us,M,m,i.
    + destruct (@VSubpattern_varN_const _ nameF 3 left) as [[|k] eq]; discriminate.
    + destruct (@VSubpattern_varN_const _ nameC 1 right) as [[|k] eq]; discriminate.
  - intros [us [M [m [i ->]]]].
    exists lhs. split; [eexists;exact active|].
    exists operator,ctor. split; [apply VSub_refl|].
    exists us,(i,(m,(M,tt))). exact (VPM_var i (VPM_var m (VPM_var M (VPM_const nameF us)))).
Qed.

Lemma match_rule e ls (env:VMatchEnv lhs) : VPatternMatches lhs e ls env ->
  exists M m i vs P, e = VApp (partial ls M m i) (cons vs P) /\
    @vrhs_apply lhs ls env rhs = VApp m P.
Proof.
  destruct e as [| | |f a| |];try contradiction.
  intros [op [vs c]].
  destruct a as [| | |a P| |];try contradiction.
  destruct c as [p c].
  destruct a as [| |a vs'| | |];try contradiction.
  destruct c as [<- [<- _]].
  destruct f as [| | |f i| |];try contradiction.
  destruct op as [_ op].
  destruct f as [| | |f m| |];try contradiction.
  destruct op as [q op].
  destruct f as [| | |f M| |];try contradiction.
  destruct op as [_ op].
  destruct f as [| |c us| | |];try contradiction.
  destruct op as [<- [<- _]].
  exists M,m,i,vs,P. split; [reflexivity|]. now rewrite <- p,<- q.
Qed.

Inductive contract : VExpr -> VExpr -> Prop :=
| fn f g a : contract f g -> contract (VApp f a) (VApp g a)
| demand us M m i a b :
    contract a b ->
    contract (VApp (partial us M m i) a) (VApp (partial us M m i) b)
| beta A b a : contract (VApp (VLam A b) a) (vinst0 b a)
| iota us M m i vs P :
    contract (VApp (partial us M m i) (cons vs P)) (VApp m P).

Theorem shape E U G e z :
  VWHRed E U pat G e z <-> contract e z.
Proof.
  split.
  - induction 1 as [f g a _ ih|f a b h _ ih|A b a|p r e ls env hit h _].
    + exact (fn a ih).
    + destruct (proj1 (major f) h) as [us [M [m [i ->]]]]. exact (demand us M m i ih).
    + apply beta.
    + destruct hit. destruct (match_rule h) as (M & m & i & vs & P & -> & eq).
      cbn [fst]. rewrite eq. apply iota.
  - induction 1 as [f g a _ ih|us M m i a b _ ih|A b a|us M m i vs P].
    + exact (VWHR_app a ih).
    + apply VWHR_major; [apply major; now exists us,M,m,i|exact ih].
    + apply VWHR_beta.
    + exact (@VWHR_extra E U pat G lhs (rhs,VCheck_true) _ us
        ((i,(m,(M,tt))),(P,tt)) active
        (VPM_app (VPM_var i (VPM_var m (VPM_var M (VPM_const nameF us))))
          (VPM_var P (VPM_const nameC vs))) I).
Qed.

Lemma partial_stuck us M m i z : ~ contract (partial us M m i) z.
Proof.
  unfold partial. intro h.
  repeat match goal with
  | h : contract _ _ |- _ => inversion h;clear h;subst
  end.
Qed.

Lemma cons_stuck vs P z : ~ contract (cons vs P) z.
Proof.
  unfold cons. intro h. inversion h;subst. match goal with
  | h : contract _ _ |- _ => inversion h end.
Qed.

Theorem unique e z : contract e z -> forall w, contract e w -> z = w.
Proof.
  induction 1 as [f g a h ih|us M m i a b h ih|A b a|us M m i vs P];
    intros w r; inversion r;subst;try reflexivity.
  - f_equal. auto.
  - exfalso. exact (partial_stuck h).
  - inversion h.
  - exfalso. exact (partial_stuck h).
  - exfalso. eapply partial_stuck; eassumption.
  - f_equal. auto.
  - exfalso. exact (cons_stuck h).
  - match goal with h : contract _ _ |- _ => inversion h end.
  - exfalso. eapply partial_stuck; eassumption.
  - exfalso. eapply cons_stuck; eassumption.
Qed.


(** The lambda-abstracted extra equation in the declarative history
    cannot itself match any pattern, regardless of the chosen relation.
    Thus the stronger bundled PatternParams hypothesis is unavailable. *)
Theorem obstruction E :
  venv_defeqs E (rule false 1 (VLParam 0)) -> ~ PatternParams E.
Proof.
  intros has [P pp].
  destruct (@pp_extra_pat E P pp 0 [] _ [VLZero] has
    (Forall_cons VLZero I (Forall_nil _)) eq_refl)
    as (p & r & ls & env & _ & bad & _).
  destruct p; exact bad.
Qed.

Inductive steps : nat -> VExpr -> VExpr -> Prop :=
| stop e : steps 0 e e
| then_step n e x y : contract e x -> steps n x y -> steps (S n) e y.

Lemma path E U G e y :
  VWHRedS E U pat G e y <-> exists n, steps n e y.
Proof.
  split.
  - intro h. apply VRTC_to_hd in h.
    induction h as [x|x z y h _ [n ih]].
    + exists 0. constructor.
    + exists (S n). exact (then_step (proj1 (shape E U G x z) h) ih).
  - intros [n h]. induction h as [|k x z y h _ ih].
    + exact VRTC_rfl.
    + exact (VRTC_head (proj2 (shape E U G x z) h) ih).
Qed.

Lemma compose n x y k z : steps n x y -> steps k y z -> steps (n+k) x z.
Proof.
  intros before after. induction before;[assumption|]. now econstructor; eauto.
Qed.

Theorem residual E U G n x y : steps n x y ->
  forall k z, steps k x z -> VWHNF E U pat G z ->
  exists l, k = n+l /\ steps l y z.
Proof.
  induction 1 as [x|n x a y h _ ih];intros k z r nf.
  - exists k. auto.
  - inversion r as [|k' x' b z' s t];subst.
    + exfalso. exact (nf a (proj2 (shape E U G _ _) h)).
    + pose proof (unique h s) as eq. subst b.
      destruct (ih k' _ t nf) as [l [-> u]]. now exists l.
Qed.

Print Assumptions major.
Print Assumptions match_rule.
Print Assumptions shape.
Print Assumptions partial_stuck.
Print Assumptions cons_stuck.
Print Assumptions unique.
Print Assumptions obstruction.
Print Assumptions path.
Print Assumptions compose.
Print Assumptions residual.
