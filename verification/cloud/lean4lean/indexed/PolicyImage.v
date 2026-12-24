(** The actual expression returned at some depth fuel, retaining
    labels. One can change the reduction policy without changing
    the expression, provided both round budgets suffice. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

Definition within mode w := used w < whnf_round_limit mode.
Definition image x y := VRTClosure raw x y /\ forall z,~raw y z.
Definition output z x y :=
  match z with
  | input=>image x y
  | restart t=>image (body t) y
  | stuck tail=>y=wrap tail x
  end.

Lemma scoped_target env w : Forall (known env) w ->
  match target w with restart t=>Arrows.scoped 0 t | _=>True end.
Proof.
  induction 1 as [|a w [_ ok] _ ih];[exact I|]. cbn [target]. destruct (opens a);[|exact I].
  unfold ready in ok. destruct (replacement a);assumption.
Qed.

Lemma sound env ps g x y f : program g x -> core f env ps g x=Accept y -> image x y.
Proof.
  intros pg eq. destruct (@core_sound env ps g f x pg) as [bad|(z & yes & path & quiet)];
    [congruence|]. rewrite yes in eq. injection eq as <-. exact (conj path (quiet_normal quiet)).
Qed.

Lemma complete env ps g x y : program g x -> image x y ->
  exists f, 2<=f /\ core f env ps g x=Accept y.
Proof.
  intros pg [path norm]. destruct (count_path path) as [n steps]. exists (n+2).
  split;[lia|exact (core_complete env ps pg steps norm (le_n _))].
Qed.

Lemma cost a w : need a w<=2.
Proof. unfold need. destruct (opens a),(replacement a),w;cbn;lia. Qed.

Lemma exit_image env ps g w x y r : program g x -> Forall (known env) w -> r<=2 ->
  ((exists f,r<=f /\ answer env ps g x f (target w)=Accept y) <-> output (target w) x y).
Proof.
  intros pg valid small. pose proof (scoped_target valid) as sc.
  destruct (target w) as [|t|tail];cbn [output answer].
  - split;[intros [f [_ eq]];eapply sound;eassumption|].
    intro ok. destruct (@complete env ps g x y pg ok) as [f [le eq]]. exists f;split;auto;lia.
  - assert (local:program g (body t)) by (exists 0,bottom,t;split;[intros i lt;lia|auto]).
    split;[intros [f [_ eq]];eapply sound;eassumption|].
    intro ok. destruct (@complete env ps g _ y local ok) as [f [le eq]]. exists f;split;auto;lia.
  - split;[intros [f [_ eq]];congruence|intro eq;exists 2;split;[lia|congruence]].
Qed.

Definition returns mode env ps g w x y :=
  exists f,whnf_method (checker_mode mode f env ps) g (wrap w x)=Accept y.

Theorem exact mode env ps g a w x y : program g x -> Forall (known env) (a::w) ->
  (returns mode env ps g (a::w) x y <->
   within mode (a::w) /\ output (target (a::w)) x y).
Proof.
  intros pg valid. rewrite <-(@exit_image env ps g _ x y (need a w) pg valid (cost a w)).
  unfold within. split.
  - intros [[|f] ok];[discriminate|]. rewrite (@method mode env ps g x pg a w f valid) in ok.
    destruct ((_<=?_) && (_<?_)) eqn:e;[|discriminate]. rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in e.
    split;[tauto|exists f;tauto].
  - intros [fits [f [le yes]]]. exists (S f).
    rewrite (@method mode env ps g x pg a w f valid),(proj2 (Nat.leb_le _ _) le),
      (proj2 (Nat.ltb_lt _ _) fits). exact yes.
Qed.

Theorem normal env ps g a w x y : program g x -> core_supported env x=true ->
  Forall (known env) (a::w) ->
  ((exists f,whnf f env ps g (wrap (a::w) x)=Accept y) <->
   within NormalReduction (a::w) /\ output (target (a::w)) x y).
Proof.
  intros pg ok valid. rewrite <-(@exact NormalReduction env ps g a w x y pg valid).
  split;intros [[|f] yes];try discriminate;exists (S f);unfold whnf in *;
    rewrite supported in * by assumption;assumption.
Qed.

Print Assumptions scoped_target.
Print Assumptions sound.
Print Assumptions complete.
Print Assumptions cost.
Print Assumptions exit_image.
Print Assumptions exact.
Print Assumptions normal.
