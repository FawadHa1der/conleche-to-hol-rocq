(** Recover the common arrow domain even when the requested batch
    is empty. In that case a selected old call supplies the domain.
    With no request or call we can discard the dictionary entirely. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable.
From Joint Require PickRead StreamRead AppendPickBatch PickBatch AutoPrior SliceRaw.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation shape := AppendPickBatch.grammar.

Definition prior env n :=
  match find_decl n env with
  | Some d =>
    match decl_value d with
    | Some (ELam _ _ x _) => StreamRead.domain x
    | _ => None
    end
  | None => None
  end.

Definition hint env rs (targets:list name) :=
  match rs,targets with
  | [],[] => Some (leaf 0)
  | [],n::_ => prior env n
  | _::_,_ => PickBatch.hint rs
  end.

Lemma normalized p a env rs : shape p a env rs ->
  shape p (StreamRead.norm a) env rs.
Proof.
  intros (ns & old & more & front & read & size & small & ->).
  exists ns,old,more. rewrite AutoPrior.normalized.
  split;[assumption|]. split;[now apply AutoPrior.portable|auto].
Qed.

Lemma existing p a env rs n : shape p a env rs -> In n p ->
  prior env n=Some (StreamRead.norm a).
Proof.
  intros (_ & old & _ & _ & read & _) mem.
  apply PickRead.slice in read as (_ & len & _ & seen).
  destruct (@PickRead.present p n mem) as [i hit].
  destruct (PickRead.position hit) as [lt ->].
  destruct (@PickRead.lookup p a env old i seen ltac:(lia)) as [w row].
  unfold prior. rewrite row. cbn [node entry exposed decl_value value].
  apply StreamRead.recover.
Qed.

Lemma incoming p a env rs : shape p a env rs -> rs<>[] ->
  PickBatch.hint rs=Some (StreamRead.norm a).
Proof.
  intros (ns & old & more & _ & _ & _ & _ & ->) live.
  unfold PickBatch.hint.
  rewrite (proj2 (@AppendPickBatch.decode old ns a more _) eq_refl).
  destruct more;[contradiction|].
  cbn [AppendPickCore.install node entry exposed decl_value value].
  apply StreamRead.recover.
Qed.

Theorem recover p a env rs targets : shape p a env rs ->
  incl targets (p++map SliceRaw.title rs) -> (rs<>[] \/ targets<>[]) ->
  hint env rs targets=Some (StreamRead.norm a) /\ shape p (StreamRead.norm a) env rs.
Proof.
  intros form sub live. split;[|now apply normalized].
  destruct rs as [|r rs].
  - destruct targets as [|n tail];[tauto|]. cbn [map] in sub. rewrite app_nil_r in sub.
    apply (@existing p a env [] n form). apply sub. now left.
  - exact (@incoming p a env (r::rs) form ltac:(discriminate)).
Qed.

Theorem choose p a env rs targets : shape p a env rs ->
  incl targets (p++map SliceRaw.title rs) ->
  exists b q,hint env rs targets=Some b /\ shape q b env rs /\
    incl targets (q++map SliceRaw.title rs).
Proof.
  intros form sub.
  destruct rs as [|r rs],targets as [|n tail].
  { exists (leaf 0),[]. split;[reflexivity|]. split;[|apply incl_refl].
    exists [],[],[]. repeat split;constructor. }
  all: destruct (@recover p a env _ _ form sub ltac:(first [left;discriminate|right;discriminate]))
    as [found accepted];exists (StreamRead.norm a),p;auto.
Qed.

Print Assumptions normalized.
Print Assumptions existing.
Print Assumptions incoming.
Print Assumptions recover.
Print Assumptions choose.
