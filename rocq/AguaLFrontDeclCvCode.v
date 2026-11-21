(** Exact original constant-value loader for declarations: name, type, then
    the level-parameter name vector. Metadata order is retained verbatim. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL.
Import ListNotations AguaL.
Unset Implicit Arguments.
Module AguaLFrontDeclCvCode.
Definition declCvBody nameGet exprGet paramPut:=Seq(Call[3%nat]nameGet[Var 0])
 (Seq(Call[4%nat]exprGet[Var 2])
 (Seq(Call[5%nat;6%nat]paramPut[Var 1])(Return[Var 3;Var 4;Var 5;Var 6]))).
Definition exactDeclCv nameGet exprGet paramPut:=FunDecl 3 7(declCvBody nameGet exprGet paramPut).
End AguaLFrontDeclCvCode.
