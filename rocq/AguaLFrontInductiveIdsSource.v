(** Source parser IDs are the actual words appended by original ifl_ids.
    Count, capacity and source-ID representability follow from the successful
    physical execution; neither decoded payload nor child calls are supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontNatIds AguaLFrontSourceBool AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsEntry
 AguaLFrontInductiveIdsSourceList ScanCursor ScanCursorNatList ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 AguaLFrontNatIds AguaLFrontSourceBool AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsRead AguaLFrontInductiveIdsNumber AguaLFrontInductiveIdsEntry
 AguaLFrontInductiveIdsSourceList ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsSource.
Local Opaque U W add indIdsReadFuel.
Lemma ind_ids_canonical entries:map(fun n=>W(Z.of_nat n))(map wordId entries)=entries.
Proof.
 induction entries as[|value entries IH];cbn[map];[reflexivity|].
 rewrite IH;f_equal;unfold wordId;symmetry;apply index_word.
Qed.
Lemma ind_ids_range entries:Forall(fun n=>Z.of_nat n<wordModulus)(map wordId entries).
Proof. induction entries as[|value entries IH];constructor;[apply word_id_range|exact IH]. Qed.
Theorem ind_ids_source p fuel name numName digitsName readName pushName allocate s start returned final ids ending:
 lookup p name=Some(exactIndIds allocate numName readName pushName)->
 IndIdsLookups p numName digitsName readName pushName allocate->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p fuel)name[start]s=Ok(returned,final)->
 locals final=locals s/\exists base count,returned=[base;count]/\
 U base=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 base(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\
 Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof.
 intros Code Lookup Ready Size Parsed Run.
 destruct(ind_ids_invoke p fuel name numName digitsName readName pushName allocate s start returned final Code Lookup Ready Run)
 as[Locals[entries[base[count[Returned[Read[Base[Count[After[Segment[Frame Prefix]]]]]]]]]]].
 unfold ScanCursorNatList.scanNatList in Parsed.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput(heap s))(Z.to_nat(U start)))91);[|discriminate].
 unfold ScanCursorNatList.scanNatListLoop in Parsed.
 change(indIdsReadFuel fuel(heap s)(add start(W(Z.of_nat 1)))=Some entries)in Read.
 rewrite index_add_word in Read.
 replace(Z.to_nat(U start)+1)%nat with(Datatypes.S(Z.to_nat(U start)))in Read by lia.
 pose proof(ind_ids_source_list _ fuel(heap s)(Z.to_nat(U start))ids ending entries Size Parsed Read)as Ids.
 split;[exact Locals|exists base,count;split;[exact Returned|split;[exact Base|split]]].
 - rewrite <-Ids,length_map;exact Count.
 - split;[exact After|split].
   + rewrite <-Ids,ind_ids_canonical;exact Segment.
   + split;[exact Frame|split;[exact Prefix|rewrite <-Ids;apply ind_ids_range]].
Qed.
End AguaLFrontInductiveIdsSource.
Print Assumptions AguaLFrontInductiveIdsSource.ind_ids_source.
