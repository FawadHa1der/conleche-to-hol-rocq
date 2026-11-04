(** The shared compiler state includes a persistent finite heap domain and
    writable-cell separation. Source size preservation and actual stable
    base registers restore these invariants at successor contexts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCompileContext
  AguaLDeclaredHeap AguaLCompilerState AguaLStableBases AguaLWriteSeparation AguaLAddressLayout.
Import ListNotations AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost AguaLCompileContext
  AguaLDeclaredHeap AguaLCompilerState AguaLStableBases AguaLWriteSeparation AguaLAddressLayout.
Set Implicit Arguments.
Module AguaLMemoryState.
Record MemoryState c t w l d budget : Prop := {
  memory_compiler : CompilerState c t w l d budget;
  memory_domain : DeclaredHeap t (AguaL.heap l);
  memory_separate : WriteSeparation c t w l d;
  memory_layout : AddressLayout t w l d
}.
Theorem step_same_sizes p fuel s l signal l' : AguaL.step p (AguaL.exec p fuel) s l=AguaL.Ok (signal,l') -> SameSizes l l'.
Proof. intro Run; exact (post_sizes (@fsound_stepExec p fuel s l empty signal l' Run (holds_empty l))). Qed.
Theorem declared_heap_sizes t l l' : DeclaredHeap t (AguaL.heap l) -> SameSizes l l' -> DeclaredHeap t (AguaL.heap l').
Proof.
  intros Domain Sizes; constructor; intros a Outside; apply length_zero_iff_nil.
  - rewrite (proj1 Sizes a),(declared_bytes Domain a Outside); reflexivity.
  - rewrite (proj2 Sizes a),(declared_words Domain a Outside); reflexivity.
Qed.
Theorem memory_post_state c t w l l' d u budget p fuel s signal : MemoryState c t w l d budget ->
  CompilerState (withFacts c (postF (boundsFacts c) s)) t w l' u budget -> StableBases d u ->
  AguaL.step p (AguaL.exec p fuel) s l=AguaL.Ok (signal,l') ->
  MemoryState (withFacts c (postF (boundsFacts c) s)) t w l' u budget.
Proof.
  intros State Compiler Bases Run; pose proof (@step_same_sizes p fuel s l signal l' Run) as Sizes; constructor.
  - exact Compiler.
  - eapply declared_heap_sizes; [exact (memory_domain State)|exact Sizes].
  - apply write_separation_context; eapply write_separation_preserved; [exact (memory_separate State)|exact Sizes|exact Bases].
  - eapply address_layout_preserved; [exact (memory_layout State)|exact Sizes|exact Bases].
Qed.
Print Assumptions memory_post_state.
End AguaLMemoryState.
