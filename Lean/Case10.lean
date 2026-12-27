import Step69
import Data69
namespace GP
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem finite10 : check M10 words10 = true := by decide +kernel
end GP
