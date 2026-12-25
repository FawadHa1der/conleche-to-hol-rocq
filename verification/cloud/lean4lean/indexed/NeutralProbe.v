(** Decide whether public weak-head success reflects halting on
    every closed untyped program, for the whole mixed grammar.
    No success premise for a type check on an arbitrary program. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomView PrefixMatchAlias SeedTower ComposeData PickTable NeutralRead NeutralCost.
From Joint Require PickRun PolicyImage PolicyTrace ComposeImage NeutralRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require ComposeInfer NeutralBatch NeutralRaw NeutralScott NeutralCases.

Definition transparent d r := (d<?normal_whnf_rounds) &&
  match r:word with []=>true | _::_=>false end.

Definition run f prior a env rs w :=
  let ns:=NeutralRaw.names prior rs in
  match NeutralRaw.run f prior a env rs with
  | None=>None
  | Some out=>
    match accept ns a out with
    | None=>None
    | Some xs=>if forallb (fun i=>i<?length xs) w then
        let '(d,r):=plan (costs xs) w in Some (out,transparent d r)
      else None
    end
  end.

Section Input.
Variables (f:nat) (prior:list name) (a:Arrows.tree) (env:environment) (rs:list input_decl)
  (w:word) (out:environment).
Local Abbreviation ns := (NeutralRaw.names prior rs).
Definition domain := NeutralRaw.grammar prior a env rs /\
  check_declarations f env rs=Accept out /\ below (length ns) w.

Lemma installed : NeutralRaw.run f prior a env rs=Some out -> exists xs,accept ns a out=Some xs.
Proof.
  rewrite NeutralRaw.exact. intros [[sep (old & more & len & vis & data & bounds)] ok].
  exists (more++old). apply (@NeutralBatch.selected ns a env old more f out sep vis
    (@NeutralRaw.size prior a old rs more len data) bounds). now rewrite <-data.
Qed.

Theorem total : (exists b,run f prior a env rs w=Some (out,b)) <-> domain.
Proof.
  unfold run,domain. rewrite <-and_assoc,<-NeutralRaw.exact.
  split.
  - intros [b yes]. destruct (NeutralRaw.run f prior a env rs) as [ds|] eqn:read;[|discriminate].
    destruct (accept ns a ds) as [xs|] eqn:found;[|discriminate].
    destruct (forallb _ _) eqn:all;[|discriminate].
    destruct (plan _ _) as [d r]. injection yes as -> _.
    apply ComposeInfer.inside in all. apply slice in found as [_ [len _]].
    now rewrite <-len.
  - intros [read valid]. destruct (installed read) as [xs found].
    rewrite read,found. apply slice in found as [_ [len _]]. rewrite len.
    rewrite (proj2 (ComposeInfer.inside _ _) valid).
    destruct (plan _ _). eexists;reflexivity.
Qed.

Theorem specification b colour :
  run f prior a env rs w=Some (out,b) ->
  (forall t,forget (colour t)=t) ->
  (b=true <-> NeutralScott.reflects ns out w colour) /\
  (b=true <-> NeutralScott.separates ns out w colour) /\
  forall q,Arrows.scoped 0 q -> (b=false <-> NeutralScott.answers ns out w colour q).
Proof.
  unfold run. destruct (NeutralRaw.run f prior a env rs) as [ds|];[|discriminate].
  destruct (accept ns a ds) as [xs|] eqn:read;[|discriminate].
  destruct (forallb _ _) eqn:vis;[|discriminate]. apply ComposeInfer.inside in vis.
  destruct (plan (costs xs) w) as [d r] eqn:route. intro yes. injection yes as -> <-.
  intro erase.
  destruct (@NeutralScott.probes ns a out xs w d r read vis route colour erase) as [test pass].
  assert (flag:transparent d r=true <-> NeutralScott.transparent d r).
  { unfold transparent,NeutralScott.transparent. rewrite andb_true_iff,Nat.ltb_lt.
    destruct r;intuition discriminate. }
  split;[now rewrite test,pass|]. split;[now rewrite pass|].
  intros q closed. rewrite (@NeutralScott.classifier ns a out xs w d r read vis route colour erase q closed).
  rewrite <-flag. now destruct (transparent d r);intuition discriminate.
Qed.

Theorem exact colour : (forall t,forget (colour t)=t) ->
  (run f prior a env rs w=Some (out,true) <->
   domain /\ NeutralScott.reflects ns out w colour).
Proof.
  intro erase. split.
  - intro yes. split;[apply total;now exists true|].
    exact (proj1 (proj1 (specification yes erase)) eq_refl).
  - intros [dom all]. destruct (proj2 total dom) as [b hit].
    now rewrite (proj2 (proj1 (specification hit erase)) all) in hit.
Qed.
End Input.

Example mixed :
  run 32 [] NeutralCases.b [] NeutralCases.reqs [1]=Some (NeutralCases.out,true) /\
  run 32 [] NeutralCases.b [] NeutralCases.reqs [3;2]=Some (NeutralCases.out,false) /\
  run 32 [] NeutralCases.b [] NeutralCases.reqs [4]=None /\
  run 32 [] NeutralCases.b [] (rev NeutralCases.reqs) []=None.
Proof. vm_compute. repeat split. Qed.
Print Assumptions installed.
Print Assumptions total.
Print Assumptions specification.
Print Assumptions exact.
Print Assumptions mixed.
