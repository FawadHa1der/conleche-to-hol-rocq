(** From actual admission to an executable slice, certified execution
    and an all-budget renaming theorem for local arguments. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias ComposeData PickTable ArrowMachine ComposeImage
  MotiveDeclHistory PrefixMatch PrefixMatchBridge PrefixMatchStream.
From Joint Require PickBatch PickRead PickAdmit PickCert PickRun PickTyped PolicyCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma visible ns a gs env : separate ns -> length gs<=length ns ->
  (forall i w,i<length gs -> find_decl (at_name ns i) (table ns a gs)=Some (node ns a i w) ->
    find_decl (at_name ns i) env=Some (node ns a i w)) ->
  PickRead.visible ns a env gs.
Proof.
  intros sep size. induction gs as [|w gs ih];[intros;exact I|]. cbn [length] in size.
  intro all. split.
  - apply ih;[lia|]. intros i v lt hit. apply all;[cbn;lia|].
    now rewrite prior by (try assumption;lia).
  - apply all;[cbn;lia|]. cbn [table find_decl node entry SeedTower.exposed decl_name].
    now rewrite name_eqb_refl.
Qed.

Theorem admitted ns a gs f env : length gs=length ns -> Forall (below (length ns)) gs ->
  check_declarations f [] (inputs ns a gs)=Accept env ->
  PickRead.accept ns a env=Some gs /\
  exists tr E, certified env tr E /\
    forall G w t n, below (length gs) w ->
    check n env [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
    PickTyped.behavior ns a env gs E G w t.
Proof.
  intros len bound ok.
  destruct (proj1 (@PickAdmit.public ns a gs f env len bound) ok) as (sep & _ & good & _ & ->).
  assert (parsed:PickRead.accept ns a (table ns a gs)=Some gs).
  { apply PickRead.slice. split;[exact sep|]. split;[assumption|].
    split;[exact good|apply visible;auto;lia]. }
  split;[assumption|].
  destruct (proj2 (@PickCert.cert ns a gs len bound) (conj sep good)) as (tr & E & cert).
  exists tr,E. split;[assumption|]. intros G w t n.
  exact (@PickTyped.checked_call ns a _ gs tr E G parsed (PickCert.pieces ns a gs) cert w t n).
Qed.

Theorem automatic f rs env : PickBatch.automatic f rs=Some env ->
  exists a ns gs tr E, PickBatch.hint rs=Some a /\ PickBatch.inspect a rs=Some (ns,gs) /\
    PickRead.accept ns a env=Some gs /\ certified env tr E /\
    forall G w t n, below (length gs) w ->
    check n env [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
    PickTyped.behavior ns a env gs E G w t.
Proof.
  unfold PickBatch.automatic. destruct (PickBatch.hint rs) as [a|];[|discriminate].
  rewrite PickBatch.public. intros [(ns & gs & len & bound & ->) ok].
  destruct (@admitted ns a gs f env len bound ok) as [parsed (tr & E & cert & done)].
  exists a,ns,gs,tr,E. split;[reflexivity|]. split;[|auto].
  rewrite PickBatch.recognize. apply (@PickAdmit.public ns a gs f env len bound) in ok. tauto.
Qed.

Theorem rename ns ms a b env other gs mode ps qs g w x f :
  PickRead.accept ns a env=Some gs -> PickRead.accept ms b other=Some gs ->
  below (length gs) w -> program g x ->
  whnf_method (checker_mode mode f env ps) g (calls ns w x) =
  whnf_method (checker_mode mode f other qs) g (calls ms w x).
Proof.
  intros left right small pg. destruct f as [|f];[reflexivity|].
  rewrite (@PickRun.method ns a env gs left mode ps g w x f small pg),
    (@PickRun.method ms b other gs right mode qs g w x f small pg).
  unfold answer. destruct ((_<=?_) && (_<?_));[|reflexivity].
  exact (@PolicyCore.stable NormalReduction env ps other qs g _ x pg).
Qed.

Print Assumptions visible.
Print Assumptions admitted.
Print Assumptions automatic.
Print Assumptions rename.
