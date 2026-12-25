(** Appending raw batches preserves all prior visible lookups.
    Certification and typed execution additionally need a certified,
    chunked prefix. Selecting the final slice alone is insufficient. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias ComposeData PickTable ArrowMachine ComposeImage
  MotiveDeclHistory PrefixMatch PrefixMatchBridge PrefixMatchStream.
From Joint Require PickBatch PickRead PickAdmit PickCert PickRun PickTyped PolicyCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From Joint Require Import AppendPickCore.
From Joint Require AppendPickAdmit AppendPickCert AppendPickBatch ComposeAdmit.

Theorem admitted ns a env old more f out :
  length (more++old)=length ns -> Forall (below (length ns)) more ->
  PickRead.accept (firstn (length old) ns) a env=Some old ->
  check_declarations f env (requests ns a old more)=Accept out ->
  PickRead.accept ns a out=Some (more++old) /\
  (forall n d,find_decl n env=Some d -> find_decl n out=Some d) /\
  (chunks env -> certifiable env ->
   exists tr E, certified out tr E /\
    forall G w t n, below (length (more++old)) w ->
    check n out [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
    PickTyped.behavior ns a out (more++old) E G w t).
Proof.
  intros len bound start ok.
  destruct (proj1 (@AppendPickAdmit.public ns a env old more f out len bound start) ok)
    as (sep & absent & free & good & room & ->).
  pose proof (proj1 (@initial ns a env old ltac:(rewrite length_app in len;lia)) start) as [_ [_ seen]].
  assert (parsed:PickRead.accept ns a (install ns a env old more)=Some (more++old)).
  { apply PickRead.slice. split;[exact sep|]. split;[assumption|].
    split;[exact good|]. exact (proj1 (@after ns a env old more sep (conj seen absent) ltac:(lia))). }
  split;[assumption|]. split.
  - intros n d hit. apply persists;[assumption|].
    intros i le lt ->. specialize (absent i le ltac:(lia)). congruence.
  - intros parts base.
    destruct (proj2 (@AppendPickCert.cert ns a env old parts more len bound start)
      (conj base (conj sep (conj absent good)))) as (tr & E & cert).
    exists tr,E. split;[assumption|]. intros G w t n.
    exact (@PickTyped.checked_call ns a _ (more++old) tr E G parsed
      (@AppendPickCert.pieces ns a env old more parts) cert w t n).
Qed.

Theorem raw f prior a env rs out : AppendPickBatch.run f prior a env rs=Some out ->
  check_declarations f env rs=Accept out /\
  (forall n d,find_decl n env=Some d -> find_decl n out=Some d) /\
  exists ns old more, prior=firstn (length old) ns /\
    PickRead.accept prior a env=Some old /\ rs=requests ns a old more /\
    PickRead.accept ns a out=Some (more++old) /\
    (chunks env -> certifiable env ->
     exists tr E, certified out tr E /\
      forall G w t n, below (length (more++old)) w ->
      check n out [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
      PickTyped.behavior ns a out (more++old) E G w t).
Proof.
  rewrite AppendPickBatch.public.
  intros [(ns & old & more & -> & start & len & bound & ->) ok].
  destruct (@admitted ns a env old more f out len bound start ok) as [parsed [preserve execute]].
  split;[assumption|]. split;[assumption|]. exists ns,old,more. auto 6.
Qed.

(** An unselected prior declaration can be exactly the requested
    identity. Both the hypothetical overlay and the original give
    identical selected rows, yet neither checking nor a certified
    extension can succeed. *)
Definition base n a := table [n] a [[]].
Definition overlay n a := install [n] a (base n a) [] [[]].

Theorem collision n a :
  certifiable (base n a) /\
  PickRead.accept [n] a (base n a)=Some [[]] /\
  PickRead.accept [n] a (overlay n a)=Some [[]] /\
  ~certifiable (overlay n a) /\
  forall f out, check_declarations f (base n a) (requests [n] a [] [[]])<>Accept out.
Proof.
  assert (sep:separate [n]) by (constructor;[tauto|constructor]).
  assert (validity:valid [[]]) by (split;constructor).
  assert (bound:Forall (below (length [n])) [[]]) by repeat constructor.
  assert (hit:find_decl n (base n a)=Some (node [n] a 0 [])).
  { cbn [base table node entry SeedTower.exposed find_decl decl_name at_name nth length].
    now rewrite name_eqb_refl. }
  split;[exact (proj2 (@PickCert.cert [n] a [[]] eq_refl bound) (conj sep validity))|].
  split.
  - apply PickRead.slice. split;[assumption|]. split;[reflexivity|].
    split;[assumption|]. split;[exact I|exact hit].
  - split.
    + apply PickRead.slice. split;[assumption|]. split;[reflexivity|].
      split;[assumption|]. split;[exact I|].
      cbn [overlay install node entry SeedTower.exposed find_decl decl_name at_name nth length List.app].
      now rewrite name_eqb_refl.
    + assert (impossible:~clear_at [n] (base n a) 0 1).
      { intro ok. specialize (ok 0 (le_n _) ltac:(lia)). change (find_decl n (base n a)=None) in ok.
        congruence. }
      split.
      * intro ok. exact (impossible (proj1 (proj2 (proj2 (proj1
          (@AppendPickCert.cert [n] a (base n a) [] (PickCert.pieces [n] a [[]]) [[]]
           eq_refl bound eq_refl) ok))))).
      * intros f out ok. exact (impossible (proj1 (proj2 (proj1
          (@AppendPickAdmit.public [n] a (base n a) [] [[]] f out eq_refl bound eq_refl) ok)))).
Qed.

Print Assumptions admitted.
Print Assumptions raw.
Print Assumptions collision.
