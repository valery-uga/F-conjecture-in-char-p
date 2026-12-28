import compiled.FiveSweepRun

/-! Compare the isolated numeric loops with the corresponding proof
definitions. Project the data in abstract form before specialization,
so the kernel never has to evaluate a large array. -/
namespace FP.Five.Sweep

private theorem centre_abstract (a b c d e f g h i j k) :
    Core.centre ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun n => a.getD n 0) := rfl

private theorem centre₀ : Core.centre inputs = centre :=
  centre_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known

private theorem rad₀ : Core.rad inputs = rad := by
  funext k
  simp only [Core.rad,rad,centre₀]

private theorem group₀ : Core.group inputs = group := by
  funext k
  simp only [Core.group,group,rad₀]

private theorem base₀ : Core.base inputs = base := by
  funext k
  simp only [Core.base,base,Core.mask40,mask40,centre₀]

private theorem image_abstract (a b c d e f g h i j k) :
    Core.image ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun x q =>
    byte b q x ||| byte c q (x >>> 8) ||| byte d q (x >>> 16) |||
    byte e q (x >>> 24) ||| byte f q (x >>> 32)) := by
  funext x q
  simp only [Core.image,Core.byte,byte]

private theorem image₀ : Core.image inputs = image :=
  image_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known

private theorem add₀ : Core.addCell inputs = addCell := by
  funext a k m
  simp only [Core.addCell,addCell,Core.pos,pos,group₀,Core.packCell,packCell,Core.key,key]

private theorem addRow_eq : Core.addRow inputs = addRow := by
  funext a i
  simp only [Core.addRow,addRow,base₀,Core.indices,indices,add₀,image₀]

theorem buckets_eq : Core.buckets inputs = buckets := by
  simp only [Core.buckets,buckets,Core.labels,labels,addRow_eq]

private theorem low_abstract (a b c d e f g h i j k) :
    Core.low ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun x => g.getD (x%16384) 0) := rfl
private theorem mid_abstract (a b c d e f g h i j k) :
    Core.mid ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun x => h.getD ((x >>> 14)%8192) 0) := rfl
private theorem top_abstract (a b c d e f g h i j k) :
    Core.top ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun x => i.getD ((x >>> 27)%8192) 0) := rfl

private theorem low₀ : Core.low inputs = low :=
  low_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known
private theorem mid₀ : Core.mid inputs = mid :=
  mid_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known
private theorem top₀ : Core.top inputs = top :=
  top_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known

private theorem near₀ : Core.near inputs = near := by
  funext x
  simp only [Core.near,near,Core.price,price,low₀,mid₀,top₀]

private theorem found_abstract (a b c d e f g h i j k) :
    Core.found ⟨a,b,c,d,e,f,g,h,i,j,k⟩ = (fun x y t =>
      k.any (fun r => r.1 == x && r.2.1 == y && decide (r.2.2 ≤ t))) := rfl

private theorem found₀ : Core.found inputs = found :=
  found_abstract cells p0 p1 p2 p3 p4 w0 w1 w2 keys known

private theorem candidate_eq : Core.candidate inputs = candidate := by
  funext x y j a b d s target budget row
  simp only [Core.candidate,candidate,Core.mask40,mask40,Core.flip,flip,Core.reverse,reverse,full,
    near₀,found₀,rad₀,low₀,mid₀,top₀]
  rfl

private theorem scan_eq : Core.scan inputs buckets = scan := by
  funext x y j a b d s p
  simp only [Core.scan,scan,candidate_eq,group₀,Core.lo,lo,Core.key,key,Core.flip,flip,
    Core.reverse,reverse,full]
  simp only [inputs]
  rfl

private theorem query_eq : Core.query inputs buckets = query := by
  funext x y j a b
  simp only [Core.query,query,scan_eq,Core.bands,bands,Core.reverse,reverse,full,near₀]
  rfl

private theorem pair_eq : Core.pair inputs buckets = pair := by
  funext i j
  simp only [Core.pair,pair,query_eq,Core.indices,indices,base₀,image₀,rad₀]

theorem test_eq (n : ℕ) : Core.test inputs n = test n := by
  simp only [Core.test,test,buckets_eq,pair_eq]

theorem tested : test 590 = true := (test_eq 590).symm.trans passed

end FP.Five.Sweep
