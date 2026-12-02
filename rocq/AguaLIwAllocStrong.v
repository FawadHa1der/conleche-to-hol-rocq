(** The actual checked allocation itself changes only its frontier. Its
    successful invocation supplies the header bound and nonwrapping sum. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLIwAlloc
 AguaLIwAllocFrame AguaLHoistFrame AguaLAllocationFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaWriteRecord AguaLIwAlloc
 AguaLIwAllocFrame AguaLHoistFrame AguaLAllocationFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLIwAllocStrong.
Local Opaque U W add set64.
Theorem allocated m base amount:
 base=frontier m->bound(W 200)(words m(tier0 1))=true->U base+U amount<wordModulus->
 AllocationFrame m(iwAllocMemory m base amount).
Proof.
 intros Base Header Small;constructor.
 - unfold iwAllocMemory;apply AguaLHoistFrame.control_write;change(73<=200);lia.
 - intros array Control Workspace;unfold iwAllocMemory;apply words_set64_other;congruence.
 - intros index Other;apply iw_alloc_control_other;congruence.
 - intros address Below;unfold readWord;rewrite iw_alloc_workspace;reflexivity.
 - unfold frontier at 2;rewrite iw_alloc_new_frontier by assumption;rewrite <-Base;pose proof(U_range amount);lia.
Qed.
Theorem invocation p fuel name s amount values final:
 lookup p name=Some exactIwAlloc->invoke p(exec p fuel)name[amount]s=Ok(values,final)->
 AllocationFrame(heap s)(heap final).
Proof.
 intros Lookup Call;destruct(iw_alloc_execution p fuel name s amount values final Lookup Call)
  as[base[Values[Base[Final[Room[Small Header]]]]]];subst final;cbn[heap].
 apply allocated;assumption.
Qed.
End AguaLIwAllocStrong.
Print Assumptions AguaLIwAllocStrong.invocation.
