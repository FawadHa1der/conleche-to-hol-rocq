#!/usr/bin/env python3
"""Bind the ordered literal dependency branches to the source Nat list."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    text = r'''From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax NatOperationChecks X64Words AguaL AguaLNatDepsBranch
 AguaLNatDepsChoice AguaCheckerNatDepsShape AguaCheckerNatPinValues.
Import ListNotations X64Words AguaL AguaLNatDepsChoice.
Unset Implicit Arguments.
Local Opaque Syntax.Name_eqb.
Definition checkerNatDepsName(index:nat):=nth(index-2)%nat checkerNatPinNames Syntax.NAnon.
Definition checkerNatDepsNames(indices:list nat):=map checkerNatDepsName indices.
Theorem checker_nat_deps_name_list query:
 (match byName checkerNatDepsName query checkerNatDepsArms with
  |Some indices=>checkerNatDepsNames indices|None=>[]end)=NatOperationChecks.natOpDeps query.
Proof.
 idtac "NAT_DEPS_NAMES_GENERIC_MAP_BEGIN".
 assert(Mapped:forall arms,
  (match byName checkerNatDepsName query arms with Some indices=>map checkerNatDepsName indices|None=>[]end)=
  fold_right(fun arm tail=>if Syntax.Name_eqb query(checkerNatDepsName(fst arm))
   then map checkerNatDepsName(snd arm)else tail)[]arms).
 { intro arms;induction arms as[|[key indices]rest IH];[reflexivity|].
   cbn[byName fold_right fst snd].
   destruct(Syntax.Name_eqb query(checkerNatDepsName key));[reflexivity|exact IH]. }
 idtac "NAT_DEPS_NAMES_LITERAL_CONVERSION_BEGIN".
 unfold checkerNatDepsNames;rewrite Mapped;reflexivity.
Qed.
Theorem checker_nat_deps_arm_indices:
 Forall(fun arm=>(2<=fst arm<17)%nat /\
  Forall(fun index=>(2<=index<17)%nat)(snd arm))checkerNatDepsArms.
Proof. idtac "NAT_DEPS_ARM_INDICES_BEGIN";repeat constructor;lia. Qed.
Theorem checker_nat_deps_arm_counts:
 Forall(fun arm=>U(AguaLNatDepsBranch.count(snd arm))=Z.of_nat(List.length(snd arm)))checkerNatDepsArms.
Proof.
 idtac "NAT_DEPS_ARM_COUNTS_BEGIN".
 unfold checkerNatDepsArms;repeat constructor;vm_compute;reflexivity.
Qed.
Theorem checker_nat_deps_source_count name:
 U(W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))=
 Z.of_nat(List.length(NatOperationChecks.natOpDeps name)).
Proof.
 idtac "NAT_DEPS_SOURCE_COUNT_BEGIN".
 destruct(byName checkerNatDepsName name checkerNatDepsArms)as[indices|]eqn:Selected.
 - pose proof(checker_nat_deps_name_list name)as Names;rewrite Selected in Names.
   rewrite <-Names;unfold checkerNatDepsNames;rewrite map_length.
   destruct(AguaLNatDepsChoice.selected checkerNatDepsName name checkerNatDepsArms indices Selected)as[key Member].
   pose proof checker_nat_deps_arm_counts as Counts;apply Forall_forall with(x:=(key,indices))in Counts;[|exact Member].
   exact Counts.
 - pose proof(checker_nat_deps_name_list name)as Names;rewrite Selected in Names.
   rewrite <-Names;vm_compute;reflexivity.
Qed.
Print Assumptions checker_nat_deps_name_list.
Print Assumptions checker_nat_deps_arm_indices.
Print Assumptions checker_nat_deps_arm_counts.
Print Assumptions checker_nat_deps_source_count.
'''
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerNatDepsChoice.v').write_text(text)
    loaded = r'''From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameStores
 AguaLArenaNameGraph AguaLFrontNameMeaning AguaLPinVectorMeaning AguaLNatDepsReads
 AguaLNatDepsChoice AguaLNatDepsDispatch AguaLNatDepsLoadedNames AguaCheckerNatDepsShape AguaCheckerNatPinValues AguaCheckerNatDepsChoice.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning
 AguaLPinVectorMeaning AguaLNatDepsReads.
Unset Implicit Arguments.
Theorem checker_nat_deps_loaded_choice graph s name:
 NameStores graph(heap s)->AguaLArenaNameGraph.nameScratchOpen graph=false->
 NamedVector(heap s)(locals s 1)checkerNatPinNames->FrontNameMeaning(heap s)(locals s 0)name->
 AguaLNatDepsDispatch.choose(loadedAll s 0 15)checkerNatDepsArms=
 AguaLNatDepsChoice.byName checkerNatDepsName name checkerNatDepsArms.
Proof.
 intros Stores Closed Vector Query;apply AguaLNatDepsChoice.agrees.
 intros key indices Member;pose proof checker_nat_deps_arm_indices as All.
 apply Forall_forall with(x:=(key,indices))in All;[|exact Member].
 destruct All as[Key Indices];cbn[fst]in Key.
 assert(At:nth_error checkerNatPinNames(key-2)=Some(checkerNatDepsName key)).
 { unfold checkerNatDepsName;apply nth_error_nth';change(key-2<21)%nat;lia. }
 pose proof(AguaLNatDepsLoadedNames.compared graph s 15 checkerNatPinNames name(key-2)
  (checkerNatDepsName key)Stores Closed Vector Query ltac:(lia)At)as Compared.
 replace(key-2+2)%nat with key in Compared by lia;exact Compared.
Qed.
Theorem checker_nat_deps_loaded_values s key indices:
 NamedVector(heap s)(locals s 1)checkerNatPinNames->In(key,indices)checkerNatDepsArms->
 Forall2(FrontNameMeaning(heap s))(map(locals(loadedAll s 0 15))indices)(checkerNatDepsNames indices).
Proof.
 intros Vector Member;unfold checkerNatDepsNames;apply AguaLNatDepsLoadedNames.selected_values.
 pose proof checker_nat_deps_arm_indices as All.
 apply Forall_forall with(x:=(key,indices))in All;[|exact Member].
 destruct All as[Key Indices];cbn[snd]in Indices.
 apply Forall_forall;intros index AtIndex.
 apply Forall_forall with(x:=index)in Indices;[|exact AtIndex].
 assert(At:nth_error checkerNatPinNames(index-2)=Some(checkerNatDepsName index)).
 { unfold checkerNatDepsName;apply nth_error_nth';change(index-2<21)%nat;lia. }
 pose proof(AguaLNatDepsLoadedNames.at_position s 15 checkerNatPinNames(index-2)
  (checkerNatDepsName index)Vector ltac:(lia)At)as Meaning.
 rewrite heap_preserved in Meaning;replace(index-2+2)%nat with index in Meaning by lia;exact Meaning.
Qed.
Print Assumptions checker_nat_deps_loaded_choice.
Print Assumptions checker_nat_deps_loaded_values.
'''
    (args.output / 'AguaCheckerNatDepsLoaded.v').write_text(loaded)
    print('Generated the literal ordered source-name dependency selection.')


if __name__ == '__main__':
    main()
