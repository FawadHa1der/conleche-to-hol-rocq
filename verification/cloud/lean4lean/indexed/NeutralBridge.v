(** Successful raw recognition gives a new mixed dictionary and,
    conditionally on certification, exact execution and typing. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation EagerPolicy WhnfPolicy.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData PickTable PickCert NeutralRead NeutralCost NeutralAdmit NeutralBatch.
From Joint Require NeutralRun NeutralEnd NeutralRaw ComposeImage AfterRun BottomEntry HorizonAdmit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma threshold f prior a env rs out :
  NeutralRaw.run f prior a env rs=Some out ->
  exists k, k<=f /\ (k=0 <-> rs=[]) /\
    forall n,NeutralRaw.run n prior a env rs=if k<=?n then Some out else None.
Proof.
  intro yes. pose proof (proj2 (proj1 (@NeutralRaw.exact f prior a env rs out) yes)) as checked.
  unfold NeutralRaw.run in yes. destruct (NeutralRaw.inspect _ _ _ _) as [[k table]|] eqn:view;[|discriminate].
  destruct (Nat.leb_spec k f);[|discriminate]. injection yes as <-.
  assert (all:forall n,NeutralRaw.run n prior a env rs=if k<=?n then Some table else None).
  { intro n. unfold NeutralRaw.run. now rewrite view. }
  exists k. split;[assumption|]. split;[|assumption].
  assert (zero:NeutralRaw.run 0 prior a env rs=Some table <-> k=0).
  { rewrite all. destruct (Nat.leb_spec k 0);[split;[lia|reflexivity]|split;[discriminate|lia]]. }
  rewrite <-zero,NeutralRaw.exact. split.
  - intros [[_ (old & more & _ & _ & data & _)] ok]. rewrite data in *.
    destruct more as [|o xs];[reflexivity|]. cbn [requests] in ok.
    apply AfterRun.snoc in ok as [mid [_ next]].
    destruct o as [w|];cbn [ask] in next;
      pose proof (BottomEntry.necessary next) as free;
      unfold request,exposed,submit,admit,checked_constant in next;
      rewrite ?free,BottomEntry.head in next;
      try rewrite HorizonAdmit.ordinary in next by assumption;
      destruct (find_decl _ _) in next;discriminate.
  - intro empty. split.
    + apply (proj1 (@NeutralRaw.exact f prior a env rs table)). rewrite all.
      now rewrite (proj2 (Nat.leb_le k f) ltac:(lia)).
    + rewrite empty in *. exact checked.
Qed.

Theorem recognized f prior a env rs out :
  NeutralRaw.run f prior a env rs=Some out ->
  let ns:=NeutralRaw.names prior rs in
  (forall n d,find_decl n env=Some d -> find_decl n out=Some d) /\
  exists xs,accept ns a out=Some xs /\
  (chunks env -> certifiable env ->
   exists tr E,certified out tr E /\ chunks out /\
     forall G w t n d r,below (length ns) w -> plan (costs xs) w=(d,r) ->
       check n out [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
       NeutralEnd.behavior ns a out E G w t d r).
Proof.
  intro ok. apply NeutralRaw.exact in ok as [[sep (old & more & len & vis & data & small)] yes].
  pose proof (@NeutralRaw.size prior a old rs more len data) as total.
  rewrite data in yes.
  destruct (@NeutralEnd.public _ _ env old more f out sep vis total small yes)
    as [preserve [read rest]].
  split;[exact preserve|]. now exists (more++old).
Qed.

(** Once the residual is nonempty its exact weak-head cost depends
    on the prefix alone. A single extra round observes the terminal. *)
Theorem neutral ns a out E G w t d i r :
  NeutralEnd.behavior ns a out E G w t d (i::r) ->
  forall mode f y,
    (whnf_method (checker_mode mode (S f) out []) (ctx G) (calls ns w (body t))=Accept y <->
      ComposeImage.need (S d)<=f /\ d<whnf_round_limit mode /\ y=calls ns (i::r) (body t)).
Proof.
  intros [_ [_ [method _]]] mode f y.
  rewrite method. cbn [NeutralRun.result_at].
  destruct (Nat.leb_spec (ComposeImage.need (S d)) f),(Nat.ltb_spec d (whnf_round_limit mode));
    cbn [andb];split;try discriminate;try (intros [le [lt ->]];try lia;reflexivity).
  intro yes. injection yes as <-. auto.
Qed.

Print Assumptions threshold.
Print Assumptions recognized.
Print Assumptions neutral.
