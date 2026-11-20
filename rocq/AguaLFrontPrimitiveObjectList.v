(** Construct actual object-list calls when each element uses one of the
    already proved primitive declaration schemas. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls
 AguaLFrontDeclUniform AguaLFrontObjectListCode AguaLFrontObjectListLoop AguaLFrontObjectListInvocation.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclPrimitive AguaLFrontDeclPrimitiveCalls
 AguaLFrontDeclUniform AguaLFrontObjectListCode AguaLFrontObjectListLoop AguaLFrontObjectListInvocation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontPrimitiveObjectList.
Definition primitiveObjectListBudget m:=declUniformFuel(declUniformFuel(declPrimitiveBudget m)).
Local Opaque exec invoke declUniformFuel declPrimitiveBudget declWordValue primitiveDeclRead.
Theorem primitive_object_list_uniform p name child fields required fuel s index:
 PrimitiveDeclProgram p->PrimitiveFields fields->
 lookup p name=Some(exactObjectList child)->lookup p child=Some(exactDecl "next_member" fields required)->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->(primitiveObjectListBudget(heap s)<=fuel)%nat->
 invoke p(exec p fuel)name[index]s=
 Ok([objectListValue(declWordValue primitiveDeclRead fields required)(heap s)index],s).
Proof.
 intros Ready Fields Lookup Child Size Enough;apply(object_list_uniform p name child
  (declWordValue primitiveDeclRead fields required)(declUniformFuel(declPrimitiveBudget(heap s))));try assumption.
 intros inner t start Budget Heap;rewrite <-Heap.
 exact(decl_uniform p child "next_member" fields required primitiveDeclRead(declPrimitiveBudget(heap t)) inner t start
 Child (primitive_decl_calls p fields(heap t)Ready Fields ltac:(rewrite Heap;exact Size))
 ltac:(rewrite Heap;exact Size)(primitive_slot_progress fields(heap t))ltac:(rewrite Heap;exact Budget)).
Qed.
End AguaLFrontPrimitiveObjectList.
Print Assumptions AguaLFrontPrimitiveObjectList.primitive_object_list_uniform.
