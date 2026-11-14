(** Actual successful key_at and the key_end -> key_at call sequence refine
    the source classifier. The earlier checked opening-quote position and
    successful nonzero terminator discharge the complete key interval. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution
 AguaLFrontKeyGroups AguaLFrontKeyOracle AguaLFrontSourceKeyInput ScanCursorKey ScanFastKey.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList
 AguaLFrontKeyEndCode AguaLFrontSourceKeyEnd AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution
 AguaLFrontKeyGroups AguaLFrontKeyOracle AguaLFrontSourceKeyInput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceKeyExecution.
Local Opaque word byte U W B UB add sub eqb.
Theorem key_at_source_invoke p fuel name s index count values final :
 lookup p name=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 (Z.to_nat(U index)+1+Z.to_nat(U count)<List.length(frontInput(heap s)))%nat ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[index;count]s=Ok(values,final) ->
 values=[W(Z.of_nat(keyCode(ScanFastKey.keyAt(frontInput(heap s))(Z.to_nat(U index))(Z.to_nat(U count)))))] /\ final=s.
Proof.
 intros Lookup Ready Interval Size Run.
 destruct(key_at_invoke p fuel name frontKeyGroups s index count values final Lookup Ready Run)as[Values State].
 rewrite(key_at_source frontKeyGroups(heap s)index count eq_refl Interval)in Values;
 [exact(conj Values State)|unfold frontInput;rewrite length_map;exact Size].
Qed.
Lemma key_end_bounds p fuel name s start ending final :
 lookup p name=Some exactKeyEnd -> Z.of_nat(List.length(bytes(heap s)243))<wordModulus ->
 invoke p(exec p fuel)name[start]s=Ok([ending],final) -> ending<>W 0 ->
 U start<=U ending /\ U ending<Z.of_nat(List.length(bytes(heap s)243)) /\ final=s.
Proof.
 intros Lookup Size Run Nonzero.
 destruct(key_end_source_invoke p fuel name s start[ending]final Lookup Size Run)as[Value State].
 injection Value as Value.
 set(e:=ScanCursorKey.keyEnd(frontInput(heap s))(Z.to_nat(U start)))in *.
 assert(NonzeroNat:(e<>0)%nat)by(intro Zero;rewrite Value,Zero in Nonzero;contradiction).
 destruct(ScanCursorKey.keyEnd_bounds(frontInput(heap s))(Z.to_nat(U start))NonzeroNat)as[Low High].
 change(Z.to_nat(U start)<=e)%nat in Low.
 change(e<List.length(frontInput(heap s)))%nat in High;unfold frontInput in High;rewrite length_map in High.
 rewrite Value,word_constant_value by lia;pose proof(U_range start);repeat split;auto;lia.
Qed.
Lemma key_count_interval m index ending : Z.of_nat(List.length(bytes m 243))<wordModulus ->
 U index<Z.of_nat(List.length(bytes m 243)) ->
 U(add index(W 1))<=U ending -> U ending<Z.of_nat(List.length(bytes m 243)) ->
 (Z.to_nat(U index)+1+Z.to_nat(U(sub ending(add index(W 1))))<List.length(frontInput m))%nat.
Proof.
 intros Size Index Low High;assert(Start:U(add index(W 1))=U index+1).
 { rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
   apply Z.mod_small;pose proof(U_range index);lia. }
 rewrite Start in Low;rewrite sub_unsigned,Start,Z.mod_small by(pose proof(U_range index);lia).
 unfold frontInput;rewrite length_map;pose proof(U_range index);pose proof(U_range ending);lia.
Qed.
Theorem key_end_classifier_sequence p keyFuel classifyFuel keyName classifyName s index ending after values final :
 lookup p keyName=Some exactKeyEnd -> lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus -> U index<Z.of_nat(List.length(bytes(heap s)243)) ->
 invoke p(exec p keyFuel)keyName[add index(W 1)]s=Ok([ending],after) -> ending<>W 0 ->
 invoke p(exec p classifyFuel)classifyName[index;sub ending(add index(W 1))]after=Ok(values,final) ->
 values=[W(Z.of_nat(keyCode(ScanFastKey.keyAt(frontInput(heap s))(Z.to_nat(U index))
  (Z.to_nat(U(sub ending(add index(W 1))))))))] /\ final=s.
Proof.
 intros Key Classify Ready Size Index KeyRun Nonzero ClassifyRun.
 destruct(key_end_bounds p keyFuel keyName s(add index(W 1))ending after Key Size KeyRun Nonzero)as[Low [High Same]].
 subst after;apply(key_at_source_invoke p classifyFuel classifyName s index(sub ending(add index(W 1)))values final
 Classify Ready);[apply key_count_interval;assumption|exact Size|exact ClassifyRun].
Qed.
Print Assumptions key_end_classifier_sequence.
End AguaLFrontSourceKeyExecution.
