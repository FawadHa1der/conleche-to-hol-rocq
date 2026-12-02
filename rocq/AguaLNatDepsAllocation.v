(** Every successfully selected literal dependency branch has the strong
    allocation footprint, including the default branch's unchanged heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites
 AguaLNatDepsBranch AguaLNatDepsDispatch AguaLAllocationFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLIwAlloc AguaLPinVectorWrites
 AguaLNatDepsBranch AguaLNatDepsDispatch AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLNatDepsAllocation.
Definition ValidArms(arms:list(nat*list nat)):=
 Forall(fun arm=>U(count(snd arm))=Z.of_nat(List.length(snd arm)))arms.
Local Opaque U W add eqb readWord invoke exec.
Lemma selected_count s arms indices:
 ValidArms arms->choose s arms=Some indices->U(count indices)=Z.of_nat(List.length indices).
Proof.
 unfold ValidArms;intro All;induction All as[|[key values]rest Head Tail IH];intro Selected;[discriminate|].
 cbn[choose]in Selected;destruct(eqb(locals s 0)(locals s key)).
 - injection Selected as Same;subst indices;exact Head.
 - exact(IH Selected).
Qed.
Theorem execution p fuel allocName arms s signal final:
 lookup p allocName=Some exactIwAlloc->ValidArms arms->
 step p(exec p fuel)(dispatch allocName arms)s=Ok(signal,final)->AllocationFrame(heap s)(heap final).
Proof.
 intros Lookup Valid Run.
 destruct(AguaLNatDepsDispatch.execution p(exec p fuel)allocName arms s signal final Run)
  as[[Choice[Signal Final]]|[indices[Choice Branch]]].
 - subst final;apply AguaLAllocationFrame.refl.
 - destruct(AguaLNatDepsBranch.execution p fuel allocName indices s signal final Lookup Branch)
    as(base & after & Base & Signal & Final & Room & NoWrap & Header & Written).
   subst final;cbn[heap].
   apply(AguaLAllocationFrame.allocated(heap s)base(count indices)
    (map(locals(entered s base(iwAllocMemory(heap s)base(count indices))))indices)after).
   + exact Base.
   + exact Header.
   + rewrite map_length;exact(selected_count s arms indices Valid Choice).
   + exact NoWrap.
   + exact Written.
Qed.
End AguaLNatDepsAllocation.
Print Assumptions AguaLNatDepsAllocation.execution.
