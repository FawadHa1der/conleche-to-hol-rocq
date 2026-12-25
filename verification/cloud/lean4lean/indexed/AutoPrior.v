(** Search the actual mixed table for a shortest prior dictionary.
    Infer the domain from the newest request. An empty batch needs
    neither a pre-existing row nor a supplied domain. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData
  PickTable MotiveDeclHistory.
From Joint Require PickAdmit PickCert PickRead ComposeAdmit ComposeInfer StreamRead StreamReadRequest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
From Joint Require Import AppendPickCore.
From Joint Require AppendPickBatch PickBatch AutoPriorOrder.
Local Abbreviation shape := AppendPickBatch.grammar.
Local Abbreviation attempt := AppendPickBatch.run.
Local Abbreviation pool := AutoPriorOrder.keys.

Lemma normalized ns a old more :
  requests ns (StreamRead.norm a) old more=requests ns a old more.
Proof.
  induction more as [|w xs ih];[reflexivity|].
  cbn [requests]. rewrite ih. unfold request,value,D.
  cbn [paint]. now rewrite StreamRead.erase.
Qed.

Lemma portable ns a env old : PickRead.accept ns a env=Some old ->
  PickRead.accept ns (StreamRead.norm a) env=Some old.
Proof.
  rewrite !PickRead.slice. intros (nd & len & good & seen).
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  clear -seen. induction old as [|w xs ih];[exact I|].
  cbn [PickRead.visible] in *. destruct seen as [vis hit].
  split;[auto|]. unfold node,value,D. cbn [paint]. now rewrite StreamRead.erase.
Qed.

(** On a nonempty batch the same prior dictionary works after erasure.
    On an empty batch no old rows need to be inspected. *)
Lemma choose ns a env rs : shape ns a env rs ->
  exists b names,PickBatch.hint rs=Some b /\ shape names b env rs /\ length names<=length ns.
Proof.
  intros (all & old & more & front & start & len & small & ->).
  unfold PickBatch.hint. rewrite (proj2 (@AppendPickBatch.decode old all a more _ ) eq_refl).
  destruct more as [|w xs].
  - exists (leaf 0),[]. split;[reflexivity|]. split;[|apply Nat.le_0_l].
    exists [],[],[]. repeat split;constructor.
  - exists (StreamRead.norm a),ns. split.
    + cbn [install node entry exposed decl_value value]. apply StreamRead.recover.
    + split;[|lia]. exists all,old,(w::xs). rewrite normalized.
      split;[assumption|]. split;[now apply portable|auto].
Qed.

Definition scan f env rs a := AutoPriorOrder.shortest (fun names=>attempt f names a env rs)
  (pool env) (length (pool env)).

Definition auto f env rs :=
  match PickBatch.hint rs with
  | None=>None
  | Some a=>match scan f env rs a with
            | None=>None
            | Some (ns,out)=>Some (ns,a,out)
            end
  end.

Lemma selected f env rs ns a out :
  auto f env rs=Some (ns,a,out) <->
  PickBatch.hint rs=Some a /\ scan f env rs a=Some (ns,out).
Proof.
  unfold auto. split.
  - destruct (PickBatch.hint rs) as [b|];[|discriminate].
    destruct (scan f env rs b) as [[names result]|] eqn:hit_scan;[|discriminate].
    intro hit. injection hit as <- <- <-. auto.
  - intros [-> ->]. reflexivity.
Qed.

Theorem sound f env rs ns a out :
  auto f env rs=Some (ns,a,out) -> attempt f ns a env rs=Some out.
Proof.
  intros hit. apply selected in hit as [_ win].
  exact (proj1 (@AutoPriorOrder.sound _ _ _ _ _ _ win)).
Qed.

Lemma coverage ns a env rs : shape ns a env rs ->
  separate ns /\ incl ns (pool env) /\ length ns<=length (pool env).
Proof.
  intros (all & old & more & _ & start & _).
  exact (AutoPriorOrder.bound start).
Qed.

Theorem minimal f env rs ns a out :
  auto f env rs=Some (ns,a,out) ->
  forall other b, shape other b env rs -> length ns<=length other.
Proof.
  intros hit other b form.
  pose proof (sound hit) as ok. apply AppendPickBatch.public in ok as [_ yes].
  destruct (choose form) as (c & names & domain & admissible & le).
  apply selected in hit as [hint win]. rewrite hint in domain. injection domain as <-.
  destruct (coverage admissible) as [nd [sub _]].
  apply Nat.le_trans with (length names);[|assumption].
  exact (@AutoPriorOrder.smallest _ (fun ns=>attempt f ns a env rs) _ _ _ _ win
    names out nd sub (proj2 (@AppendPickBatch.public f names a env rs out) (conj admissible yes))).
Qed.

Theorem exact f env rs out :
  (exists ns a,auto f env rs=Some (ns,a,out)) <->
  (exists names b,shape names b env rs) /\ check_declarations f env rs=Accept out.
Proof.
  split.
  - intros (ns & a & found). apply sound,AppendPickBatch.public in found as [form yes].
    split;[now exists ns,a|assumption].
  - intros [[names [b form]] yes].
    destruct (choose form) as (a & ns & hint & ready & _).
    destruct (coverage ready) as [nd [sub le]].
    destruct (scan f env rs a) as [[picked result]|] eqn:win.
    + assert (found:auto f env rs=Some (picked,a,result)) by (apply selected;auto).
      pose proof (sound found) as ok. apply AppendPickBatch.public in ok as [_ check].
      rewrite yes in check. injection check as <-. now exists picked,a.
    + pose proof (@AutoPriorOrder.none _ (fun ns=>attempt f ns a env rs)
        _ _ win ns nd sub le) as fail.
      cbn beta in fail. rewrite (proj2 (@AppendPickBatch.public f ns a env rs out) (conj ready yes)) in fail.
      discriminate.
Qed.

Print Assumptions normalized.
Print Assumptions portable.
Print Assumptions choose.
Print Assumptions selected.
Print Assumptions sound.
Print Assumptions coverage.
Print Assumptions minimal.
Print Assumptions exact.
