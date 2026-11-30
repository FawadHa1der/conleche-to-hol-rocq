(** The original tag-six declaration row points to the complete ordered
    permanent ConstantInfo vector and carries its exact common parameter count. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontInductiveInstallMap.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclRowMeaning AguaLFrontInductiveInstallMap.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRowMeaning.
Definition PermanentIndRow levels m row lower infos params:=exists base count parameterWord,
 declarationRow m row=[W 6;W 0;base;count;parameterWord;W 0;W 0;W 0]/\
 U count=Z.of_nat(List.length infos)/\U parameterWord=Z.of_nat params/\PermanentInfoVector levels m lower base infos.
End AguaLFrontInductiveRowMeaning.
