(** Successful original per-constructor checks compose into the exact source
    constructor-ordering recursion, retaining its last-match lookup semantics. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax ScanTypes ExportC.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderSource.
Theorem order_type_cons lookup params allNames allCtors owner name rest ordinal record records:
 ExportC.orderTypeCtors lookup params allNames allCtors owner[name]ordinal=inr[record]->
 ExportC.orderTypeCtors lookup params allNames allCtors owner rest(S ordinal)=inr records->
 ExportC.orderTypeCtors lookup params allNames allCtors owner(name::rest)ordinal=inr(record::records).
Proof.
 intros One Rest;cbn[ExportC.orderTypeCtors]in One|-*.
 destruct(ExportC.findLastCtor name allNames allCtors)as[chosen|]eqn:Found;[|discriminate].
 destruct(ctorCidx chosen)as[index|]eqn:Index;cbn[ExportC.bind]in One|-*.
 all:try(match type of One with context[Nat.eqb ?left ?right]=>destruct(Nat.eqb left right);cbn[ExportC.bind]in One|-*;[|discriminate]end).
 all:destruct(ctorInduct chosen)as[ownerId|]eqn:Owner;cbn[ExportC.bind]in One|-*.
 all:try(match type of One with context[ExportC.name ?lk ?id]=>destruct(ExportC.name lk id)as[error|ownerName]eqn:Name;cbn[ExportC.bind]in One|-*;[discriminate|]end).
 all:try(match type of One with context[Syntax.Name_eqb ?left ?right]=>destruct(Syntax.Name_eqb left right);cbn[ExportC.bind]in One|-*;[|discriminate]end).
 all:destruct(ExportC.expr lookup(cvType(ctorCV chosen)))as[error|ty]eqn:Ty;cbn[ExportC.bind]in One|-*;[discriminate|].
 all:destruct(Nat.eqb(params+ctorNumFields chosen)(ExportC.indPiTeleLen ty));cbn[ExportC.bind]in One|-*;[|discriminate].
 all:injection One as <-;rewrite Rest;reflexivity.
Qed.
End AguaLFrontInductiveOrderSource.
Print Assumptions AguaLFrontInductiveOrderSource.order_type_cons.
