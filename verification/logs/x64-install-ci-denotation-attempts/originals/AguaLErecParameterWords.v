(** Source-only successor. Read the actual DLP copy back from the reserved
    EREC prefix. The final eight CI stores cannot overwrite that prefix.
    Name-mask identities come from the incoming represented name graph. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaWriteRecordValue.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLFrontNameMeaning.
From ConLeche Require Import AguaLFrontPoolReadList.
From ConLeche Require Import AguaLFrontParamPutRoom.
From ConLeche Require Import AguaLFrontParamPutValues.
From ConLeche Require Import AguaLInstallNameMask.
From ConLeche Require Import AguaLDlpCopy.
From ConLeche Require Import AguaLDlpCopyWords.
From ConLeche Require Import AguaLErecWritePrefix.
From ConLeche Require Import AguaLErecAlloc.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiFrame.
From ConLeche Require Import AguaLErecCiPool.
From ConLeche Require Import AguaLErecStoredFields.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState AguaLArenaMemory
 AguaLArenaWriteRecordValue AguaLArenaNameStores AguaLFrontNameMeaning AguaLFrontPoolReadList
 AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLDlpCopy AguaLDlpCopyWords
 AguaLErecWritePrefix AguaLErecAlloc AguaLErecAllocMeaning AguaLErecInitializedPool AguaLErecCiCode AguaLErecStoredFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLErecParameterWords.
Local Opaque U W add readWord set64.
Lemma successor_word n:add(W 1)(W(Z.of_nat n))=W(Z.of_nat(Datatypes.S n)).
Proof.
 unfold add;rewrite !U_W;change(W(1+(Z.of_nat n mod wordModulus))=W(Z.of_nat(Datatypes.S n))).
 rewrite Z.add_comm,W_add_mod,Nat2Z.inj_succ;f_equal;lia.
Qed.
Lemma successor_address base n:
 add(add base(W 1))(W(Z.of_nat n))=add base(W(Z.of_nat(Datatypes.S n))).
Proof. rewrite add_assoc,successor_word;reflexivity. Qed.
Theorem source_indexed count m base:
 sourceWords m base count=
 map(fun n=>mask32(readWord m(tier0 68)(add base(W(Z.of_nat n)))))(seq 0 count).
Proof.
 revert base;induction count as[|count IH];intro base;[reflexivity|].
 cbn[sourceWords seq map];rewrite add_zero,IH,<-seq_shift,map_map.
 f_equal;apply map_ext;intro n;cbn[Datatypes.S];rewrite successor_address;reflexivity.
Qed.
Theorem source_parameters m base count:
 sourceWords m(add(W 1)base)(Z.to_nat(U count))=map mask32(paramWords m base count).
Proof. rewrite source_indexed;unfold paramWords,paramAddress;rewrite map_map;reflexivity. Qed.
Theorem named_parameters names m base count values:
 NameStores names m->Forall2(FrontNameMeaning m)(paramWords m base count)values->
 sourceWords m(add(W 1)base)(Z.to_nat(U count))=paramWords m base count.
Proof.
 intros Stores Meanings;rewrite source_parameters;induction Meanings;[reflexivity|].
 cbn[map];rewrite IHMeanings;unfold mask32 at 1.
 rewrite(AguaLInstallNameMask.identity names m _ _ Stores H);reflexivity.
Qed.
Theorem write_field values m base n:
 U base+Z.of_nat(List.length values)<wordModulus->
 U base+Z.of_nat(List.length values)<=Z.of_nat(List.length(words m(tier0 136)))->
 (n<List.length values)%nat->
 readWord(writeWords m base values)(tier0 136)(add base(W(Z.of_nat n)))=nth n values(W 0).
Proof.
 revert m base n;induction values as[|value rest IH];intros m base n Small Room Inside;[cbn[List.length]in Inside;lia|].
 cbn[List.length]in Small,Room,Inside;rewrite Nat2Z.inj_succ in Small,Room.
 assert(Next:U(add base(W 1))=U base+1).
 { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1).
   apply Z.mod_small;pose proof(U_range base);lia. }
 destruct n as[|n];cbn[writeWords nth].
 - rewrite add_zero,earlier.
   + apply read_word_here;unfold bound;apply Z.ltb_lt;lia.
   + rewrite Next;lia.
   + rewrite Next;lia.
 - rewrite <-successor_address;apply IH.
   + rewrite Next;lia.
   + rewrite size_set64,Next;lia.
   + lia.
Qed.
Theorem written_slice values m base:
 U base+Z.of_nat(List.length values)<wordModulus->
 U base+Z.of_nat(List.length values)<=Z.of_nat(List.length(words m(tier0 136)))->
 recordWords(writeWords m base values)base(List.length values)=values.
Proof.
 intros Small Room;unfold recordWords.
 transitivity(map(fun n=>nth n values(W 0))(seq 0(List.length values))).
 - apply map_ext_in;intros n Member;apply in_seq in Member;apply write_field;try assumption;lia.
 - apply list_from_indices.
Qed.
Theorem invocation p fuel name allocName copyName index kind s values final:
 AguaLErecAllocMeaning.PoolSmall(heap s)->lookup p name=Some(ciFunction allocName copyName)->
 lookup p allocName=Some allocFunction->lookup p copyName=Some(copyFunction copyName)->
 invoke p(exec p fuel)name[index;kind]s=Ok(values,final)->
 exists lo amount base pointer,
 lo=readWord(heap s)(tier0 67)(add(W 3)(mul(W 8)index))/\
 amount=readWord(heap s)(tier0 67)(add(W 4)(mul(W 8)index))/\
 base=readWord(heap s)(tier0 1)(W 129)/\values=[pointer]/\
 U pointer=U base+U amount/\
 recordWords(heap final)base(Z.to_nat(U amount))=map mask32(paramWords(heap s)lo amount).
Proof.
 intros Small Lookup AllocLookup CopyLookup Run.
 destruct(AguaLErecCiPool.meaning p fuel name allocName copyName index kind s values final
  Small Lookup AllocLookup CopyLookup Run)
 as(lo & amount & base & pointer & copy & Lo & Amount & Base & Values & Copied & Heap & Pointer & Room & Rest).
 assert(Length:List.length(sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount)))=Z.to_nat(U amount))
 by apply source_length.
 assert(Natural:Z.of_nat(Z.to_nat(U amount))=U amount)by(apply Z2Nat.id;exact(proj1(U_range amount))).
 assert(NoWrap:U pointer+8<wordModulus)by(unfold PoolSmall in Small;lia).
 assert(Prefix:recordWords(heap final)base(Z.to_nat(U amount))=recordWords copy base(Z.to_nat(U amount))).
 { unfold recordWords;apply map_ext_in;intros n Member;apply in_seq in Member.
   assert(Address:U(add base(W(Z.of_nat n)))=U base+Z.of_nat n).
   { apply(address base(U amount));pose proof(U_range base);lia. }
   rewrite Heap,AguaLErecCiFrame.earlier.
   - unfold allocated;apply read_word_set64_other;discriminate.
   - exact NoWrap.
   - rewrite Address,Pointer;rewrite <-Natural;lia. }
 assert(SliceSmall:U base+Z.of_nat(List.length(sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount))))<wordModulus).
 { rewrite Length,Natural,<-Pointer;lia. }
 assert(SliceRoom:U base+Z.of_nat(List.length(sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount))))<=
  Z.of_nat(List.length(words(allocated(heap s)base amount)(tier0 136)))).
 { rewrite Length,Natural;unfold allocated;rewrite size_set64;lia. }
 pose proof(written_slice(sourceWords(heap s)(add(W 1)lo)(Z.to_nat(U amount)))
  (allocated(heap s)base amount)base SliceSmall SliceRoom)as Written.
 rewrite Length in Written.
 exists lo,amount,base,pointer;split;[exact Lo|split;[exact Amount|split;[exact Base|split;[exact Values|split;[exact Pointer|]]]]].
 rewrite Prefix,Copied,Written;apply source_parameters.
Qed.
End AguaLErecParameterWords.
Print Assumptions AguaLErecParameterWords.invocation.
