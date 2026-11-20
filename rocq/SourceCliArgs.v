(** Actual CLI argument order, early errors, flag precedence and dispatch.
    Text is Unicode scalar-value content; numeric conversion is the pinned
    String/Slice operation, and diagnostic quoting is the source display. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ScanTypes SourceCliNat DisplayEscape.
Import ListNotations.
Open Scope list_scope.
Unset Implicit Arguments.
Module SourceCliArgs.
Definition Text:=list nat.
Definition lit:=ScanTypes.bytes.
Fixpoint equal(a b:Text):bool:=match a,b with
 |[],[]=>true|x::xs,y::ys=>(x=?y)&&equal xs ys|_,_=>false end.
Fixpoint strip(prefix value:Text):option Text:=match prefix,value with
 |[],_=>Some value|x::xs,y::ys=>if x=?y then strip xs ys else None|_,_=>None end.
Record Args:=mkArgs{mode:CheckMode;progress:nat;jobs:option nat;noMark:bool;files:list Text;bad:option Text}.
Definition initial:=mkArgs ModeVerified 0 None false[]None.
Definition setMode a m:=mkArgs m(progress a)(jobs a)(noMark a)(files a)(bad a).
Definition setProgress a n:=mkArgs(mode a)n(jobs a)(noMark a)(files a)(bad a).
Definition setJobs a n:=mkArgs(mode a)(progress a)(Some n)(noMark a)(files a)(bad a).
Definition setMark a:=mkArgs(mode a)(progress a)(jobs a)true(files a)(bad a).
Definition pushFile a s:=mkArgs(mode a)(progress a)(jobs a)(noMark a)(files a++[s])(bad a).
Definition fail a msg:=mkArgs(mode a)(progress a)(jobs a)(noMark a)(files a)(Some msg).
Definition progressStride v:Text+nat:=match SourceCliNat.toNat v with
 |Some 0=>inl(lit("--progress takes a declaration stride of at least 1 (a decimal numeral); omit the flag for no heartbeat"%string))
 |Some n=>inr n
 |None=>inl(lit("--progress takes a declaration stride (a decimal numeral of at least 1), got "%string)++DisplayEscape.str v)end.
Definition jobsCount v:Text+nat:=match SourceCliNat.toNat v with
 |Some 0=>inl(lit("--jobs takes a worker count of at least 1 (a decimal numeral); omit the flag for one worker per hardware thread"%string))
 |Some n=>inr n
 |None=>inl(lit("--jobs takes a worker count (a decimal numeral of at least 1), got "%string)++DisplayEscape.str v)end.
(** Left stops immediately; right continues with the remaining arguments. *)
Definition step s a:Args+Args:=
 if equal s(lit("--verified"%string))then inr(setMode a ModeVerified)else
 if equal s(lit("--trusted"%string))then inr(setMode a ModeTrusted)else
 if equal s(lit("--progress"%string))then inr(setProgress a 1)else
 if equal s(lit("--no-mark-persistent"%string))then inr(setMark a)else
 match strip(lit("--progress="%string))s with
 |Some v=>match progressStride v with inl msg=>inl(fail a msg)|inr n=>inr(setProgress a n)end
 |None=>match strip(lit("--jobs="%string))s with
   |Some v=>match jobsCount v with inl msg=>inl(fail a msg)|inr n=>inr(setJobs a n)end
   |None=>if equal s(lit("--jobs"%string))then inl(fail a(lit("--jobs takes a worker count: --jobs=<n>; omit the flag for one worker per hardware thread"%string)))
     else match strip[45]s with
       |Some _=>inl(fail a(lit("unknown option "%string)++DisplayEscape.str s))
       |None=>inr(pushFile a s)end end end.
Fixpoint parse argv a:=match argv with []=>a|s::rest=>match step s a with inl stopped=>stopped|inr next=>parse rest next end end.
Definition workerCount a hw:=match jobs a with Some n=>n|None=>if hw=?0 then 1 else hw end.
Inductive Dispatch:=Help|Bad(message:Text)|Usage|Check(file:Text)(selectedMode:CheckMode)(stride workers:nat)(skipMark:bool).
Definition dispatch argv hw:=if existsb(fun s=>equal s(lit("--help"%string)))argv then Help else
 let a:=parse argv initial in match bad a with
 |Some msg=>Bad msg|None=>match files a with
   |[file]=>Check file(mode a)(progress a)(workerCount a hw)(noMark a)|_=>Usage end end.
End SourceCliArgs.
