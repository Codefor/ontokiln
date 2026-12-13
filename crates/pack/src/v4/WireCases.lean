import crates.pack.src.v4.RdfWire

namespace RDF.WireCases
open Wire
theorem byte_boundary :
    bitmap [true,false,false,false,false,false,false,true,true] = [129,1] ∧
    bitmap [] = [] := by decide

end RDF.WireCases
