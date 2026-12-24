(** Active rules keyed to executable lookup. Delta requires the
    actual transparent declaration and a reading of its stored body.
    Neither eliminator compares indices or level instances. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition twin_op := vpattern_varN (VPConst nameF) 4.
Definition label b := side b nameL nameR.
Definition twin_rule b := VPApp twin_op (VPConst (label b)).
Definition twin_rhs b : VPatternRHS (twin_rule b) :=
  @VRHS_var (twin_rule b) (inl (side b (Some (Some None)) (Some None))).

Definition body ds n B := exists c e,
  find_decl n ds = Some c /\ transparent c /\ decl_value c = Some e /\
  read (decl_params c) 0 e = Some B.

Inductive rules (ds:environment) : VPatRel :=
| extract : entries ds Direct -> @rules ds lhs (WrappedRunPattern.rhs,VCheck_true)
| choose b : both ds -> @rules ds (twin_rule b) (twin_rhs b,VCheck_true)
| expand n B (closed:vclosed B) :
    body ds n B -> @rules ds (VPConst n) (VRHS_fixed B closed,VCheck_true).

Definition binary us M l r i := VApp (VApp (VApp (VApp (VConst nameF us) M) l) r) i.
Definition atom b vs := VConst (label b) vs.

Definition demand ds f :=
  (entries ds Direct /\ exists us M m i, f = partial us M m i) \/
  (both ds /\ exists us M l r i, f = binary us M l r i).

Lemma major ds f : VIsMajorPremise (rules ds) f <-> demand ds f.
Proof.
  split.
  - intros [p [[r used] [p1 [p2 [sub [ls [env h]]]]]]].
    destruct used as [one|b two|n B cl df].
    + left. split;[exact one|]. apply WrappedRunPattern.major.
      exists lhs. split;[eexists;exact active|]. exists p1,p2. split;[exact sub|now exists ls,env].
    + inversion sub as [|? ? left|? ? right|];subst.
      * destruct f as [| | |f i| |]; try contradiction. destruct h as [_ h].
        destruct f as [| | |f r| |]; try contradiction. destruct h as [_ h].
        destruct f as [| | |f l| |]; try contradiction. destruct h as [_ h].
        destruct f as [| | |f M| |]; try contradiction. destruct h as [_ h].
        destruct f as [| |c us| | |]; try contradiction. destruct h as [<- _].
        right. split;[exact two|now exists us,M,l,r,i].
      * destruct (@VSubpattern_varN_const _ nameF 4 left) as [[|k] eq];discriminate.
      * inversion right.
    + inversion sub.
  - intros [[one [us [M [m [i ->]]]]]|[two [us [M [l [r [i ->]]]]]]].
    + exists lhs. split; [eexists;exact (extract one)|].
      exists operator,WrappedRunPattern.ctor. split; [apply VSub_refl|].
      exists us,(i,(m,(M,tt))). exact (VPM_var i (VPM_var m (VPM_var M (VPM_const (rec_name owner) us)))).
    + exists (twin_rule true). split; [eexists;exact (choose true two)|].
      exists twin_op,(VPConst nameL). split; [apply VSub_refl|].
      exists us,(i,(r,(l,(M,tt)))).
      exact (VPM_var i (VPM_var r (VPM_var l (VPM_var M (VPM_const nameF us))))).
Qed.

Lemma twin_match b e us (env:VMatchEnv (twin_rule b)) :
  VPatternMatches (twin_rule b) e us env ->
  exists M l r i vs, e = VApp (binary us M l r i) (atom b vs) /\
    @vrhs_apply (twin_rule b) us env (twin_rhs b) = side b l r.
Proof.
  destruct e as [| | |f a| |];try contradiction. intros [o [vs c]].
  destruct a as [| |a vs'| | |];try contradiction. destruct c as [<- [<- _]].
  destruct f as [| | |f i| |];try contradiction. destruct o as [_ o].
  destruct f as [| | |f r| |];try contradiction. destruct o as [p o].
  destruct f as [| | |f l| |];try contradiction. destruct o as [q o].
  destruct f as [| | |f M| |];try contradiction. destruct o as [_ o].
  destruct f as [| |c ls| | |];try contradiction. destruct o as [<- [<- _]].
  exists M,l,r,i,vs. split; [reflexivity|]. rewrite <- p,<- q. destruct b;reflexivity.
Qed.

Inductive move (ds:environment) : VExpr -> VExpr -> Prop :=
| fn f g a : move ds f g -> move ds (VApp f a) (VApp g a)
| arg f a b : demand ds f -> move ds a b -> move ds (VApp f a) (VApp f b)
| beta A b a : move ds (VApp (VLam A b) a) (vinst0 b a)
| delta n us B : body ds n B -> vclosed B -> move ds (VConst n us) (vinstL us B)
| first us M m i vs P : entries ds Direct ->
    move ds (VApp (partial us M m i) (cons vs P)) (VApp m P)
| second us M l r i b vs : both ds ->
    move ds (VApp (binary us M l r i) (atom b vs)) (side b l r).

Theorem shape E U G ds e z : VWHRed E U (rules ds) G e z <-> move ds e z.
Proof.
  split.
  - induction 1 as [f g a _ ih|f a b h _ ih|A b a|p r e ls env used h _].
    + exact (fn a ih).
    + exact (arg (proj1 (major _ _) h) ih).
    + apply beta.
    + destruct used as [one|b two|n B cl df].
      * destruct (match_rule h) as (M & m & i & vs & P & -> & eq).
        cbn [fst]. rewrite eq. now apply first.
      * destruct (twin_match h) as (M & l & r & i & vs & -> & eq).
        cbn [fst]. rewrite eq. now apply second.
      * destruct e;try contradiction. destruct h as [<- [<- _]]. now apply delta.
  - induction 1 as [f g a _ ih|f a b h _ ih|A b a|n us B df cl|us M m i vs P one|us M l r i b vs two].
    + exact (VWHR_app a ih).
    + apply VWHR_major; [now apply major|exact ih].
    + apply VWHR_beta.
    + exact (@VWHR_extra E U (rules ds) G (VPConst n) _ _ us tt
        (expand cl df) (VPM_const n us) I).
    + exact (@VWHR_extra E U (rules ds) G lhs _ _ us ((i,(m,(M,tt))),(P,tt))
        (extract one) (VPM_app (VPM_var i (VPM_var m (VPM_var M (VPM_const (rec_name owner) us))))
          (VPM_var P (VPM_const maker vs))) I).
    + destruct b; [specialize (choose true two) as ch|specialize (choose false two) as ch].
      all: match type of ch with @rules _ ?p ?r0 => refine (@VWHR_extra E U (rules ds) G p r0 _ us
        ((i,(r,(l,(M,tt)))),tt) ch
        (VPM_app (VPM_var i (VPM_var r (VPM_var l (VPM_var M (VPM_const nameF us)))))
          (VPM_const _ vs)) I) end.
Qed.

Print Assumptions major.
Print Assumptions twin_match.
Print Assumptions shape.
