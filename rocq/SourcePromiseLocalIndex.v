(** Local declaration pushes shadow deferred reads exactly as the source
    indexed environment does. A newly installed name is answered locally;
    only a miss queries the original worker view. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourcePromiseQueryProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseLocalIndex.
Module Q:=SourcePromiseQueryProgram.
Fixpoint extend fe added:=match added with []=>fe|ci::rest=>SourceIndex.push(extend fe rest)ci end.
Fixpoint find added name:Q.Program(option ConstantInfo):=match added with
 |[]=>Q.constant(option ConstantInfo)name(fun answer=>Q.ret(option ConstantInfo)answer)
 |ci::rest=>if Name_eqb(ci_name ci)name then Q.ret(option ConstantInfo)(Some ci)else find rest name end.
Theorem below fe added:SourceIndexBelow.Below fe->SourceIndexBelow.Below(extend fe added).
Proof. intro Good;induction added;cbn[extend];[exact Good|apply SourceIndexBelow.push;exact IHadded]. Qed.
Theorem exact fe added:SourceIndexBelow.Below fe->forall name,
 Q.interpret(option ConstantInfo)(find added name)(SourceIndex.find fe)(SourceIndex.rawTable fe)=SourceIndex.find(extend fe added)name.
Proof.
 intro Good;induction added;intro name;cbn[find extend];[reflexivity|].
 rewrite(SourceIndexBelow.find_push _ a(below fe added Good)name).
 destruct(Name_eqb(ci_name a)name);[reflexivity|apply IHadded].
Qed.
Theorem raw fe added name:SourceIndex.rawTable(extend fe added)name=SourceIndex.rawTable fe name.
Proof. induction added;cbn[extend SourceIndex.push SourceIndex.rawTable SourceIndex.tableIndex];assumption||reflexivity. Qed.
Theorem constants fe added:env_consts(SourceIndex.environment(extend fe added))=added++env_consts(SourceIndex.environment fe).
Proof. induction added;cbn[extend SourceIndex.push SourceIndex.environment env_consts app];[reflexivity|rewrite IHadded;reflexivity]. Qed.
Theorem tables fe added:env_tables(SourceIndex.environment(extend fe added))=env_tables(SourceIndex.environment fe).
Proof. induction added;cbn[extend SourceIndex.push SourceIndex.environment env_tables];assumption||reflexivity. Qed.
End SourcePromiseLocalIndex.
Print Assumptions SourcePromiseLocalIndex.exact.
