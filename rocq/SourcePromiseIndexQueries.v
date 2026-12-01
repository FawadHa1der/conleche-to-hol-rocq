(** Gated table/projection queries and the indexed-structure diagnostic
    predicate follow the actual source lookup and short-circuit order. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex CachedIndexedInference SourcePromiseQueryProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseIndexQueries.
Module Q:=SourcePromiseQueryProgram.
Definition constant name:=Q.constant(option ConstantInfo)name(fun answer=>Q.ret(option ConstantInfo)answer).
Definition raw name:=Q.table(option ProjTable)name(fun answer=>Q.ret(option ProjTable)answer).
Definition table name:=Q.bind(option ConstantInfo)(option ProjTable)(constant name)(fun found=>
 match found with Some _=>raw name|None=>Q.ret(option ProjTable)None end).
Definition projection name index:=Q.bind(option ProjTable)(option ProjEntry)(table name)(fun found=>
 Q.ret(option ProjEntry)(match found with Some entry=>if Nat.ltb index(pt_numFields entry)then Some(ProjTable_entry entry index)else None|None=>None end)).
Definition indexed T sn i nArgs:Q.Program bool:=if Name_eqb T sn then
 Q.constant bool T(fun found=>match found with
 |Some(CIInd _ caps)=>match caps_ctors caps with
 |[ctor]=>if Nat.ltb(caps_nparams caps)nArgs then Q.constant bool ctor(fun ci=>Q.ret bool(match ci with Some(CICtor _ _ nF)=>Nat.ltb i nF|_=>false end))else Q.ret bool false
 |_=>Q.ret bool false end
 |_=>Q.ret bool false end)else Q.ret bool false.
Theorem table_exact fe name:Q.interpret(option ProjTable)(table name)(SourceIndex.find fe)(SourceIndex.rawTable fe)=SourceIndex.findTable fe name.
Proof. unfold table;rewrite Q.bind_interpret;cbn[constant Q.interpret];unfold SourceIndex.findTable;destruct(SourceIndex.find fe name);reflexivity. Qed.
Theorem projection_exact fe name index:Q.interpret(option ProjEntry)(projection name index)(SourceIndex.find fe)(SourceIndex.rawTable fe)=SourceIndex.findProj fe name index.
Proof. unfold projection;rewrite Q.bind_interpret,table_exact;reflexivity. Qed.
Theorem indexed_exact constants tables T sn i nArgs:Q.interpret bool(indexed T sn i nArgs)constants tables=CachedIndexedInference.indexedStructLike constants T sn i nArgs.
Proof.
 unfold indexed,CachedIndexedInference.indexedStructLike;destruct(Name_eqb T sn);[|reflexivity].
 cbn[Q.interpret];destruct(constants T)as[ci|];[destruct ci|];try reflexivity.
 destruct(caps_ctors caps)as[|ctor rest];[reflexivity|].
 destruct rest;[|reflexivity];destruct(Nat.ltb(caps_nparams caps)nArgs);reflexivity.
Qed.
End SourcePromiseIndexQueries.
Print Assumptions SourcePromiseIndexQueries.projection_exact.
Print Assumptions SourcePromiseIndexQueries.indexed_exact.
