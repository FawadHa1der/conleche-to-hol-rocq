(** The exact local constructor-check interface used by the ordering loop.
    Its concrete instance comes from original vi_ctor and protected parsed
    inputs, not a new execution axiom. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax ExportC X64Words AguaL AguaLFrontNameMeaning AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderResult.
Import ListNotations X64Words AguaL AguaLFrontNameMeaning AguaLFrontInductiveOrderProtected AguaLFrontInductiveOrderResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderCtorContract.
Definition orderCtorArgs target ordinal owner params budget nameBase count ctorBase:=
 [target;W(Z.of_nat ordinal);owner;W(Z.of_nat params);budget;nameBase;W(Z.of_nat count);ctorBase].
Definition OrderCtorCorrect p source params budget nameBase ctorNames ctorBase records original output:=
 forall fuel s target name ordinal ownerHandle owner returned final,
 OrderProtected original(heap s)output(List.length ctorNames)->
 FrontNameMeaning(heap s)target name->FrontNameMeaning(heap s)ownerHandle owner->Z.of_nat ordinal<wordModulus->
 invoke p(exec p fuel)"vi_ctor"(orderCtorArgs target ordinal ownerHandle params budget nameBase(List.length ctorNames)ctorBase)s=Ok(returned,final)->
 final=s/\exists pointer record,returned=[pointer]/\CtorPointer ctorBase records pointer record/\
 ExportC.orderTypeCtors source params ctorNames records owner[name]ordinal=inr[record].
End AguaLFrontInductiveOrderCtorContract.
