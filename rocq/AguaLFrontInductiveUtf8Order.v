(** Constructor ordering depends on names and telescope lengths, which the
    concrete byte-string interpretation preserves. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax ScanTypes ExportC AguaLFrontInductiveUtf8Lookup.
Import ListNotations ScanTypes AguaLFrontInductiveUtf8Lookup.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Order.
Section Related.
Variables left right:ExportC.Lk.
Hypothesis Names:forall i,ExportC.name left i=ExportC.name right i.
Hypothesis Exprs:forall i,ResultShape ExprShape(ExportC.expr left i)(ExportC.expr right i).
Theorem order_type_shape params allNames allCtors owner names:forall index,
 ExportC.orderTypeCtors left params allNames allCtors owner names index=
 ExportC.orderTypeCtors right params allNames allCtors owner names index.
Proof.
 induction names as[|name names IH];intro index;cbn[ExportC.orderTypeCtors];[reflexivity|].
 destruct(ExportC.findLastCtor name allNames allCtors)as[c|];[|reflexivity].
 destruct(ctorCidx c)as[ci|];[destruct(Nat.eqb ci index);cbn[ExportC.bind];[|reflexivity]|cbn[ExportC.bind]].
 all:destruct(ctorInduct c)as[iw|];cbn[ExportC.bind].
 all:try(rewrite Names;destruct(ExportC.name right iw)as[err|nm];cbn[ExportC.bind];[reflexivity|];
   destruct(Name_eqb nm owner);cbn[ExportC.bind];[|reflexivity]).
 all:pose proof(Exprs(cvType(ctorCV c)))as Related;
   destruct(ExportC.expr left(cvType(ctorCV c)))as[e|a],(ExportC.expr right(cvType(ctorCV c)))as[f|b];
   cbn[ResultShape ExprShape]in Related;try contradiction;cbn[ExportC.bind].
 all:try(now subst f).
 all:destruct Related as[Length Rest];rewrite Length;
   destruct(Nat.eqb(params+ctorNumFields c)(ExportC.indPiTeleLen b));[now rewrite IH|reflexivity].
Qed.
Theorem order_shapes params allNames allCtors owners:forall listed,
 ExportC.orderCtors left params allNames allCtors owners listed=
 ExportC.orderCtors right params allNames allCtors owners listed.
Proof.
 induction owners as[|owner owners IH];intros[|names listed];cbn[ExportC.orderCtors];try reflexivity.
 rewrite order_type_shape;destruct(ExportC.orderTypeCtors right params allNames allCtors owner names 0);cbn[ExportC.bind];[reflexivity|now rewrite IH].
Qed.
End Related.
End AguaLFrontInductiveUtf8Order.
Print Assumptions AguaLFrontInductiveUtf8Order.order_shapes.
