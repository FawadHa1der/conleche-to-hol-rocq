(** The core state carried by the original rec_decl_obj local slots and
    the strict source object's remaining computation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Scan ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontSourceMemberView AguaLFrontSourceObjectPrefix.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontSourceMemberView AguaLFrontSourceObjectPrefix.
Unset Implicit Arguments.
Module AguaLFrontDeclCoreObjectState.
Definition localDeclCore s:=DeclCore(locals s 2%nat)(locals s 3%nat)(locals s 4%nat)(locals s 5%nat).
Record CoreObjectFrame m i want s:Prop:={
 core_object_heap:heap s=m;
 core_object_cursor:locals s 0%nat=W(Z.of_nat i);
 core_object_want:locals s 1%nat=W(Z.of_nat(wantCode want))}.
Definition CoreObjectPost kind m result ending signal final:=match signal with
 |Returned values=>hd(W 0)values=W(Z.of_nat ending)/\exists seen,
   Nat.land seen(ordinaryRequired kind)=ordinaryRequired kind/\
   DeclCorePayload m(ordinaryParamBit kind)seen(declCoreSlots values)result
 |Normal=>exists i seen next,CoreObjectFrame m i false final/\
   DeclCorePayload m(ordinaryParamBit kind)seen(localDeclCore final)next/\
   successOnly(scanLoop(ordinaryFields kind)(ordinaryRequired kind)(frontInput m)i false seen next)=Some(result,ending)
 |Broke=>False end.
Lemma core_source_inside State(fields:Key->option(Slot State))required b i want seen(source result:State)ending:
 successOnly(scanLoop fields required b i want seen source)=Some(result,ending)->(i<List.length b)%nat.
Proof.
 intro Success;destruct(lt_dec i(List.length b));[assumption|].
 unfold scanLoop in Success;replace(List.length b-i)%nat with 0%nat in Success by lia;discriminate.
Qed.
End AguaLFrontDeclCoreObjectState.
Print Assumptions AguaLFrontDeclCoreObjectState.core_source_inside.
