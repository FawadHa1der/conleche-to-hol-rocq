(** The ROM frontend is the same L syntax with a selected byte input fixed
    to literal bytes and its input-dependent callees consistently renamed. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Unset Implicit Arguments.
Module AguaLInputSpecialization.
Definition specializeBytes input data source:=match source with
 |ArrBytes a=>if Nat.eqb a input then RomBytes data else source
 |RomBytes _=>source end.
Fixpoint specializeExpr input data expression:=match expression with
 |Const v=>Const v|Var x=>Var x
 |Binary op a b=>Binary op(specializeExpr input data a)(specializeExpr input data b)
 |Ld8 a i=>if Nat.eqb a input then Ldc data(specializeExpr input data i)else Ld8 a(specializeExpr input data i)
 |Ld64 a i=>Ld64 a(specializeExpr input data i)
 |Len8 a=>if Nat.eqb a input then Const(W(Z.of_nat(List.length data)))else Len8 a
 |Len64 a=>Len64 a
 |CmpW op a b=>CmpW op(specializeExpr input data a)(specializeExpr input data b)
 |Ldc data' i=>Ldc data'(specializeExpr input data i)
 |Glob g=>Glob g
 |Ld64T a t i=>Ld64T a(specializeExpr input data t)(specializeExpr input data i)
 |Len64T a t=>Len64T a(specializeExpr input data t)
 |Ld8x8 source i=>Ld8x8(specializeBytes input data source)(specializeExpr input data i)
 |Ld32T a t i=>Ld32T a(specializeExpr input data t)(specializeExpr input data i)
 |Ld32H a t i high=>Ld32H a(specializeExpr input data t)(specializeExpr input data i)high end.
Definition specializeArray input data array:=match array with
 |Plain a=>Plain a|Tier a t=>Tier a(specializeExpr input data t)end.
Fixpoint specializeCond input data condition:=match condition with
 |Compare op a b=>Compare op(specializeExpr input data a)(specializeExpr input data b)
 |CAnd a b=>CAnd(specializeCond input data a)(specializeCond input data b)
 |COr a b=>COr(specializeCond input data a)(specializeCond input data b)
 |CNot c=>CNot(specializeCond input data c)end.
Fixpoint specializeStmt input data rename command:=match command with
 |Skip=>Skip|Assign x e=>Assign x(specializeExpr input data e)
 |St8 a i e=>St8 a(specializeExpr input data i)(specializeExpr input data e)
 |St64 a i e=>St64 a(specializeExpr input data i)(specializeExpr input data e)
 |Seq a b=>Seq(specializeStmt input data rename a)(specializeStmt input data rename b)
 |Ite c a b=>Ite(specializeCond input data c)(specializeStmt input data rename a)(specializeStmt input data rename b)
 |While c b=>While(specializeCond input data c)(specializeStmt input data rename b)
 |Break=>Break|Return values=>Return(map(specializeExpr input data)values)
 |Call slots name args=>Call slots(rename name)(map(specializeExpr input data)args)
 |Stop e=>Stop(specializeExpr input data e)|GSet g e=>GSet g(specializeExpr input data e)
 |St64T a t i e=>St64T a(specializeExpr input data t)(specializeExpr input data i)(specializeExpr input data e)
 |Copy64 d di s si n=>Copy64(specializeArray input data d)(specializeExpr input data di)(specializeArray input data s)(specializeExpr input data si)(specializeExpr input data n)
 |Copy8W d di source si n=>Copy8W(specializeArray input data d)(specializeExpr input data di)(specializeBytes input data source)(specializeExpr input data si)(specializeExpr input data n)
 |Scan8 slot source i e classes=>Scan8 slot(specializeBytes input data source)(specializeExpr input data i)(specializeExpr input data e)classes
 |St32T a t i e=>St32T a(specializeExpr input data t)(specializeExpr input data i)(specializeExpr input data e)end.
Definition specializeFunction input data rename fd:=FunDecl(nparams fd)(nlocals fd)(specializeStmt input data rename(body fd)).
End AguaLInputSpecialization.
