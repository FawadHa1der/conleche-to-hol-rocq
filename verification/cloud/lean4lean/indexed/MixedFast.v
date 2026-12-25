(** Infer a smallest mixed dictionary and a common domain, including
    old calls demanded only by the query. Check the actual batch and
    recover the query positions in the selected dictionary. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable
  SliceNames SliceRaw SliceDemand SlicePrune.
From Joint Require AppendPickBatch PickRead MixedOld MixedNew MixedHint MixedShape
  MixedPrune NeutralRaw NeutralBridge.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition form p a env rs targets :=
  NeutralRaw.grammar p a env rs /\ incl targets (NeutralRaw.names p rs).

Section Read.
Variables (env:environment) (rs:list input_decl) (targets:list name).
Local Abbreviation table := (MixedOld.project env).
Local Abbreviation batch := (map MixedNew.project rs).
Local Abbreviation ns p := (NeutralRaw.names p rs).
Definition hint := MixedHint.hint table batch targets.
Definition prior a := MixedPrune.select a table batch targets.
Definition run f :=
  match hint with
  | None=>None
  | Some a=>let p:=prior a in
    match NeutralRaw.run f p a env rs,PickRead.decode (ns p) (term targets) with
    | Some out,Some w=>Some (p,a,w,out)
    | _,_=>None end
  end.

Lemma project p a :
  form p a env rs targets <->
  separate (ns p) /\ MixedPrune.supports p a table batch targets.
Proof.
  unfold form,MixedPrune.supports. rewrite MixedShape.iff_project,MixedNew.titles.
  unfold NeutralRaw.names. tauto.
Qed.

Lemma recover p a :
  form p a env rs targets ->
  exists b,hint=Some b /\ form (prior b) b env rs targets.
Proof.
  rewrite project. intros [apart [shape sub]].
  destruct (@MixedHint.choose p a table batch targets shape sub) as (b & q & yes & ok & inc).
  destruct (@MixedPrune.extract q b table batch targets (conj ok inc)) as [done [_ min]].
  exists b. split;[assumption|]. apply project. split;[|exact done].
  destruct (@MixedPrune.required p a table batch targets (conj shape sub)) as [cl req].
  eapply MixedPrune.narrow;[exact apart|exact (min _ cl req)|].
  exact (SliceNames.unique (proj1 (proj1 (raw _ _ _ _) (proj1 done)))).
Qed.

Lemma selected f p a w out :
  run f=Some (p,a,w,out) <->
  hint=Some a /\ p=prior a /\ NeutralRaw.run f p a env rs=Some out /\
  PickRead.decode (ns p) (term targets)=Some w.
Proof.
  unfold run. split.
  - destruct hint as [b|];[|discriminate].
    destruct (NeutralRaw.run _ _ _ _ _) as [ds|] eqn:go;[|discriminate].
    destruct (PickRead.decode _ _) as [u|] eqn:read;[|discriminate].
    intro ok. injection ok as <- <- <- <-. auto.
  - intros (-> & -> & go & read). now rewrite go,read.
Qed.

Lemma decode p w : PickRead.decode (ns p) (term targets)=Some w ->
  below (length (ns p)) w /\ map (at_name (ns p)) w=targets.
Proof.
  intro hit. apply PickRead.decoded in hit as [eq small]. split;[assumption|].
  rewrite <-SliceNames.translate in eq.
  now rewrite <- (SliceDemand.read targets),eq,SliceDemand.read.
Qed.

Lemma sound f p a w out : run f=Some (p,a,w,out) ->
  form p a env rs targets /\ check_declarations f env rs=Accept out.
Proof.
  rewrite selected. intros (_ & _ & hit & read).
  apply NeutralRaw.exact in hit as [ok yes]. apply decode in read as [small back].
  split;[split;[exact ok|rewrite <-back;now apply part]|assumption].
Qed.

Theorem exact f out :
  (exists p a w,run f=Some (p,a,w,out)) <->
  (exists p a,form p a env rs targets) /\ check_declarations f env rs=Accept out.
Proof.
  split.
  - intros (p & a & w & hit). destruct (sound hit) as [valid ok].
    split;[now exists p,a|assumption].
  - intros [(p & a & ok) yes]. destruct (recover ok) as (b & right & good & sub).
    destruct (translate_back sub) as (w & small & back).
    exists (prior b),b,w. apply selected. split;[assumption|]. split;[reflexivity|].
    split;[now apply NeutralRaw.exact|].
    rewrite <-back,translate. apply PickRead.encode;[exact (proj1 good)|assumption].
Qed.

Theorem least_names f p a w out : run f=Some (p,a,w,out) ->
  forall q b,form q b env rs targets -> incl p q.
Proof.
  intro hit. pose proof (proj1 (sound hit)) as here.
  apply selected in hit as [_ [eq _]]. subst p.
  apply project in here as [_ shape]. destruct (MixedPrune.extract shape) as [_ [_ min]].
  intros q b ok. apply project in ok as [_ supp].
  destruct (MixedPrune.required supp). now apply min.
Qed.

Theorem fuels f p a w out : run f=Some (p,a,w,out) ->
  exists k,k<=f /\ (k=0 <-> rs=[]) /\
    forall g, run g=if k<=?g then Some (p,a,w,out) else None.
Proof.
  rewrite selected. intros (h & -> & raw & read).
  destruct (NeutralBridge.threshold raw) as (k & fits & empty & all).
  exists k. split;[exact fits|]. split;[exact empty|].
  intro g. unfold run. rewrite h,all,read. now destruct (k<=?g).
Qed.
End Read.

Print Assumptions project.
Print Assumptions recover.
Print Assumptions selected.
Print Assumptions decode.
Print Assumptions sound.
Print Assumptions exact.
Print Assumptions least_names.
Print Assumptions fuels.
