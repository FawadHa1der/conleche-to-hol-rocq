(** Permuting the submission order can invalidate a certified history
    without changing a single final lookup. All names here are ordinary
    and the public checker can have arbitrarily large fuel. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable MotiveDeclHistory.
From Joint Require PickAdmit PickCert ComposeAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition proper : graph := [[0];[]].
Definition reversed : graph := [[];[1]].

Lemma distinct x y : x<>y -> separate [x;y].
Proof.
  intro ne. unfold separate. constructor;[cbn;intuition congruence|].
  constructor;[cbn;tauto|constructor].
Qed.

Lemma permutation x y a :
  inputs [y;x] a reversed=rev (inputs [x;y] a proper) /\
  table [y;x] a reversed=rev (table [x;y] a proper).
Proof. now split. Qed.

Lemma lookup x y a n : x<>y ->
  find_decl n (table [y;x] a reversed)=find_decl n (table [x;y] a proper).
Proof.
  intro ne. cbn [reversed proper find_decl table node entry exposed decl_name at_name length nth].
  destruct (name_eqb n x) eqn:hx,(name_eqb n y) eqn:hy;try reflexivity.
  apply name_eqb_eq in hx. apply name_eqb_eq in hy. congruence.
Qed.

Theorem history x y a : x<>y ->
  certifiable (table [x;y] a proper) /\ ~certifiable (table [y;x] a reversed).
Proof.
  intro ne. split.
  - apply (proj2 (@PickCert.cert [x;y] a proper eq_refl ltac:(repeat constructor))).
    split;[now apply distinct|]. cbn [proper valid]. repeat constructor.
  - rewrite (@PickCert.cert [y;x] a reversed eq_refl ltac:(repeat constructor)).
    intros [_ [_ [bad _]]]. inversion bad. cbn [length] in *. lia.
Qed.

Theorem acceptance x y a f : x<>y -> PickAdmit.ordinary x -> PickAdmit.ordinary y ->
  ComposeAdmit.limit a proper<=f ->
  check_declarations f [] (inputs [x;y] a proper)=Accept (table [x;y] a proper).
Proof.
  intros ne p q room.
  apply (proj2 (@PickAdmit.public [x;y] a proper f _ eq_refl ltac:(repeat constructor))).
  split;[now apply distinct|]. split;[now repeat constructor|].
  split;[cbn [valid proper];repeat constructor|auto].
Qed.

Theorem refusal x y a f : x<>y -> PickAdmit.ordinary x -> PickAdmit.ordinary y ->
  check_declarations f [] (rev (inputs [x;y] a proper))=
  if 2<=?f then Reject UnknownConstant else Decline OutOfFuel.
Proof.
  intros ne p q. pose proof (@PickAdmit.step [y;x] a
    (@distinct y x ltac:(congruence)) ltac:(now repeat constructor) [] [1] f
    ltac:(cbn;lia) ltac:(repeat constructor)) as bad.
  rewrite <- (proj1 (permutation x y a)).
  cbn [table length] in bad.
  cbn [inputs reversed List.app length check_declarations]. rewrite bad.
  destruct (2<=?f);reflexivity.
Qed.

Theorem reserved n a : name_mem n reserved_names=true ->
  certifiable (table [n] a [[]]) /\
  forall f out,check_declarations f [] (inputs [n] a [[]])<>Accept out.
Proof.
  intro closed. split.
  - apply (proj2 (@PickCert.cert [n] a [[]] eq_refl ltac:(repeat constructor))).
    split;[constructor;[cbn;tauto|constructor]|]. cbn [valid]. repeat constructor.
  - intros f out ok.
    destruct (@PickAdmit.guards [n] a [[]] f out eq_refl ok) as [_ safe].
    apply Forall_inv in safe. unfold PickAdmit.ordinary in safe. congruence.
Qed.


Example blocked a :
  certifiable (table [nat_name] a [[]]) /\
  forall f out,check_declarations f [] (inputs [nat_name] a [[]])<>Accept out.
Proof. exact (@reserved nat_name a eq_refl). Qed.

(** Omitting the whole-list reference bound would be unsound. The
    out-of-range default NameAnon can equal the first actual name.
    Both generators then emit exactly the well-ordered pair above. *)
Example overflow a f : ComposeAdmit.limit a proper<=f ->
  ~valid [[2];[]] /\
  certifiable (table [NameAnon;index 7] a [[2];[]]) /\
  check_declarations f [] (inputs [NameAnon;index 7] a [[2];[]])=
    Accept (table [NameAnon;index 7] a [[2];[]]).
Proof.
  intro room. split.
  - intros [bad _]. inversion bad. cbn [length] in *. lia.
  - split.
    + exact (proj1 (@history NameAnon (index 7) a ltac:(discriminate))).
    + exact (@acceptance NameAnon (index 7) a f ltac:(discriminate) eq_refl eq_refl room).
Qed.

Print Assumptions distinct.
Print Assumptions permutation.
Print Assumptions lookup.
Print Assumptions history.
Print Assumptions acceptance.
Print Assumptions refusal.
Print Assumptions reserved.
Print Assumptions blocked.
Print Assumptions overflow.
